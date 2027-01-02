module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Trial

/-! Locality, centering and canonicity of the same physical column on a genuine moving window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Neighbor (Position)
open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}


open Placement (pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable {V : Fields X Z} {T : Laws A X S} {ξ : X} {J : ℕ}

variable (h : Position l g y R j q Z x) (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)
    (b : Column g R β hc hκ hz hh D hN hs ξ Y F V T)


open Exact (Local Normal Evolves)
open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Residual (scale_slice time_limit)
open scoped RealInnerProductSpace

local notation "H₀" => Placement.field hκ hz Y R j y x n
local notation "H₁" => Placement.field hκ hz V R j y x n
local notation "Q₁" => Perturb.branch hc hκ hz Y F V T R j y x n
include h in
omit [Nonempty A] [NormedSpace ℝ X] in
theorem placed (hv : ∀ i, Jet.Tame g R Z (Jet.following Z) (Jet.input hκ hz Y F i))
    (n : ℕ) : Local l y q 7 (Placement.field hκ hz Y R j y x n) := by
  intro k hk B hB
  obtain ⟨_,_,hu⟩ := Residual.pull h.scale h.room h.tends h.bounded
    (Polynomial.leading_tame (N := n) («U» := Jet.input hκ hz Y F) (fun i _ => hv i))
    8 7 (by decide)
  obtain ⟨d,hd,hu⟩ := (hu B hB).field k hk
  refine ⟨d,hd,?_⟩
  filter_upwards [hu,h.letters B hB] with s hs hl
  rw [hl]
  rw [← Polynomial.curve_eq] at hs
  simpa only [Jet.curve,Prod.fst_sum,Prod.smul_fst,Jet.input,Jet.point,
    Placement.field,Polynomial.field] using hs


include h b in
set_option maxHeartbeats 1700000 in
theorem canonical (hq : ∀ s, Lower (q s) κ) (n : ℕ) :
    Exact.Normal β hκ l y hq (Placement.field hκ hz V R j y x n) := by
  intro B hB
  have ht := time_limit l y B
  have hu := eventually_all.mpr fun i : Fin n =>
    (b.equations i.val).and (Perturb.field_converges b i.val)
  filter_upwards [h.interior B,h.letters B hB,ht.eventually h.small,
    ht.eventually (h.tends.eventually hu)] with s hi hl hx hu
  have h₁ (i : Fin n) := ((hu i).1 (x s.1)).1 _ hi.upper.le
  have h₂ := Converges.sum (fun i : Fin n => (hu i).2 _ hx _ hi.upper.le)
    (fun i => (y s.1^8)^(i.val+1))
  refine ⟨Polynomial.invariant (fun i hi => (h₁ ⟨i,hi⟩).1) _,?_,?_⟩
  · rw [hl]
    unfold Actual.Physical.Centered
    rw [show summed (Z (j s.1) (slot R j s)) (Placement.field hκ hz V R j y x n s) = _ from h₂,inner_sum]
    exact sum_eq_zero fun i _ => by
      have hz := (h₁ i).2
      unfold Actual.Physical.Centered at hz
      rw [real_inner_smul_right,hz,mul_zero]
  have hw (r : Letters A) (hr : r = Z (j s.1) (slot R j s)) (hp : Lower r κ) :
      Jet.canonical (positive hp hκ) (summed r (Placement.field hκ hz V R j y x n s)) = Placement.field hκ hz V R j y x n s := by
    subst r
    rw [show summed (Z (j s.1) (slot R j s)) (Placement.field hκ hz V R j y x n s) = _ from h₂,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
  exact hw _ hl (hq s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
