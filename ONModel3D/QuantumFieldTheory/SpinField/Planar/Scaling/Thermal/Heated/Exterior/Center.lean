module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-! Physical separation for moving sites and a mesh-independent
moment bound. The radius is the same for every comparison leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter Finset MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Dose.Prediction (Clear)
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a B C ε : ℝ} {F : Bond.Test}
    {z : ℕ → I → Site} {X : I → Point 2} {W : I → ℕ → Observable}

def Centers (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (z : ℕ → I → Site) (X : I → Point 2) : Prop :=
  Tendsto (fun i => Stress.position (reciprocal (u i) (hu i)) ∘ z i) atTop (𝓝 X)

def Space (X : I → Point 2) (a : ℝ) : Prop :=
  ∀ i j, i ≠ j → 8*a < dist (X i) (X j)

omit [DecidableEq I] in
theorem room (hi : Function.Injective X) : ∃ a > (0:ℝ), Space X a := by
  have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), Space X a := by
    unfold Space
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    have hv : Tendsto (fun a : ℝ => 8*a) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 8)
    exact (hv.eventually_lt_const (dist_pos.mpr (hi.ne hij))).mono fun _ h _ => h
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and hh).exists

omit [Fintype I] [DecidableEq I] in
theorem rounded_centers (hs : StrictMono u) (hu : ∀ i, 0 < u i) (X : I → Point 2) :
    Centers u hu (fun i => Collision.cell (reciprocal (u i) (hu i)) ∘ X) X :=
  tendsto_pi_nhds.mpr fun j => (tendsto_rounded (X j)).comp
    (Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal hs hu))

omit [DecidableEq I] in
theorem Centers.clear (hz : Centers u hu z X) (ht : Tendsto u atTop atTop)
    (ha : 0 < a) (hs : Space X a) :
    ∀ᶠ i in atTop, Clear (z i) (fun _ => ⌊a * (u i : ℝ)⌋₊) univ := by
  have h₀ := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp ht
  have hl : Tendsto (fun i => 8*a + 2/(u i : ℝ)) atTop (𝓝 (8*a)) := by
    simpa only [add_zero,Function.comp_apply] using! (h₀.const_div_atTop 2).const_add (8*a)
  have hd : ∀ᶠ i in atTop, ∀ j l, j ≠ l →
      4 * (⌊a * (u i : ℝ)⌋₊ : ℝ) + 4 * (⌊a * (u i : ℝ)⌋₊ : ℝ) + 2 <
        dist (z i j) (z i l) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases he : j = l
    · exact .of_forall fun _ hh => (hh he).elim
    have hh := (tendsto_pi_nhds.mp hz j).dist (tendsto_pi_nhds.mp hz l)
    filter_upwards [hl.eventually_lt hh (hs j l he)] with i hi _
    change 8*a + 2/(u i : ℝ) < dist (Stress.position (reciprocal (u i) (hu i)) (z i j))
      (Stress.position (reciprocal (u i) (hu i)) (z i l)) at hi
    have hh' : dist (Stress.position (reciprocal (u i) (hu i)) (z i j))
        (Stress.position (reciprocal (u i) (hu i)) (z i l)) =
        (u i:ℝ)⁻¹ * dist (z i j) (z i l) := dist_sample_site (reciprocal (u i) (hu i)) _ _
    rw [hh'] at hi
    have hp : 0 < (u i : ℝ) := Nat.cast_pos.mpr (hu i)
    rw [lt_inv_mul_iff₀ hp,mul_add,mul_div_cancel₀ _ hp.ne'] at hi
    linarith only [hi,Nat.floor_le (show 0 ≤ a * (u i:ℝ) by positivity)]
  filter_upwards [hd,(floor_large ht ha).eventually (eventually_gt_atTop 0)] with i hi hj
  exact fun l _ => ⟨hj,hi l⟩

def Budget (u : ℕ → ℕ) (a B : ℝ) (W : I → ℕ → Observable) : Prop :=
  ∀ j, ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (W j i) ∧
    prediction (W j i) ⌊a * (u i : ℝ)⌋₊ ≤ B

omit [DecidableEq I] in
theorem budget (ht : Tendsto u atTop atTop) (ha : 0 < a)
    (hf : ∀ j, ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (W j i))
    (hg : ∀ j, ∃ F, Approx ν hS p u hu a (W j) 1 F) :
    ∃ B > (0 : ℝ), Budget u a B W := by
  choose Y hy using hg
  refine ⟨(∑ j, ‖Y j‖) + 1,by positivity,fun j => ?_⟩
  exact (hf j).and (((hy j).bounded ht ha (hf j)).mono fun _ hi =>
    hi.trans (add_le_add_left (single_le_sum (f := fun j => ‖Y j‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)) _))

theorem Budget.compare (hb : Budget u a B W)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto u atTop atTop)
    (ha : 0 < a) (hs : Space X a) (hB : 0 < B) (hε : 0 < ε)
    (hC : 0 < C) (hc : ∀ r : ℕ, 2 ≤ r →
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hz : Centers u hu z X) {Y : I → Bond.Test}
    (hy : ∀ j, Approx ν hS p u hu a (W j) ε (Y j)) :
    ∀ᶠ i in atTop, |scoreAt ν z W i -
      scoreAt ν z (fun j => shade ν hS p u hu (Y j)) i| ≤ replacementCost I C B ε :=
  approximate hν ht ha hC hc (hz.clear ht ha hs) hB hε hb hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
