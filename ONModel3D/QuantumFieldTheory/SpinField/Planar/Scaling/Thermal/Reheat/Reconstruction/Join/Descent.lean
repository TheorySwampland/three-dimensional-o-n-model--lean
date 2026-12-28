module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Price.Pair

/-! Descend one pair in the inversion inequality. The pole stays
outside the open patch. The auxiliary pair may approach any point
of the patch distinct from the finitely many old insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Length (Band)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {n : ℕ} {Δ : ℝ} {X : Config 2 n} {x y : Point 2} {V : Set (Point 2)}

def Bound (P : FieldLaw 2) (Δ : ℝ) (V : Set (Point 2)) (n : ℕ) : Prop :=
  ∀ (s : Fin n → Bool) (X : Config 2 n), Function.Injective X → (∀ i, X i ∈ V) →
    reading P s X ≤ FirstZero.Ball.weight (-Δ) X * reading P s (positions X)

private theorem inverted_insert (X : Config 2 n) (x y : Point 2) :
    positions (insert X x y) =
      insert (positions X) (UniqueCFT.Kelvin.inv x) (UniqueCFT.Kelvin.inv y) := by
  funext i
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) i
  · rfl
  · rfl
  · simp only [positions,insert,Fin.cons_succ]

private theorem factor (Δ : ℝ) (X : Config 2 n) (hx : x ≠ 0) (hy : y ≠ 0) (c : ℝ) :
    FirstZero.Ball.weight (-Δ) (insert X x y) * c / powerKernel Δ x y =
      FirstZero.Ball.weight (-Δ) X *
        (c / powerKernel Δ (UniqueCFT.Kelvin.inv x) (UniqueCFT.Kelvin.inv y)) := by
  let Y : Config 2 2 := ![x,y]
  have ha : Away Y := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  let w := FirstZero.Ball.weight (-Δ) Y
  have hw : w ≠ 0 := left_ne_zero_of_mul ((FirstZero.Ball.weight_cancel Δ ha).trans_ne one_ne_zero)
  have hk : powerKernel Δ x y =
      w * powerKernel Δ (UniqueCFT.Kelvin.inv x) (UniqueCFT.Kelvin.inv y) := by
    change powerKernel Δ (Y 0) (Y 1) = w * powerKernel Δ (positions Y 0) (positions Y 1)
    rw [FirstZero.Ball.power_positions Δ ha,← mul_assoc]
    exact (congrArg (· * powerKernel Δ (Y 0) (Y 1))
      (FirstZero.Ball.weight_cancel Δ ha) |>.trans (one_mul _)).symm
  have he : FirstZero.Ball.weight (-Δ) (insert X x y) =
      w * FirstZero.Ball.weight (-Δ) X := by
    unfold w
    rw [FirstZero.Ball.weight,Fin.prod_univ_succ,Fin.prod_univ_succ,
      FirstZero.Ball.weight,Fin.prod_univ_two,mul_assoc]
    simp only [insert,Fin.cons_succ,Fin.cons_zero]
    rfl
  rw [he,hk,mul_assoc w,mul_div_mul_left _ _ hw,mul_div_assoc]

theorem Bound.drop (he : Bound P Δ V (n + 2))
    (h : Realization S b a z P) (hS : IsRawField S) (hs : Scales P Δ) (hΔ : 0 < Δ)
    (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V) :
    Bound P Δ V n := by
  intro s X hi hx
  obtain ⟨w,hw⟩ := hne
  obtain ⟨u,hu,hfu⟩ := (infinite_of_mem_nhds w (ho.mem_nhds hw)).exists_notMem_finite
    (Set.finite_range X)
  have hux : ∀ i, u ≠ X i := fun i e => hfu ⟨i,e.symm⟩
  have h0 : u ≠ 0 := fun e => hz (e ▸ hu)
  have hui := UniqueCFT.Kelvin.inv_bijective.injective
  have hK : Tendsto UniqueCFT.Kelvin.inv (𝓝[≠] u) (𝓝[≠] (UniqueCFT.Kelvin.inv u)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(UniqueCFT.Kelvin.inv_smooth h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hui.ne hv
  have hl := collapse h hS hs hΔ s hi hux
  have hr := ((collapse h hS hs hΔ s (inverted hi) (fun i => hui.ne (hux i))).comp hK).const_mul
    (FirstZero.Ball.weight (-Δ) X)
  refine le_of_tendsto_of_tendsto hl hr ?_
  have ht : Tendsto (fun v => v) (𝓝[≠] u) (𝓝 u) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (ho.eventually_mem hu),
    eventually_all.mpr fun i => ht.eventually_ne (hux i)] with v hv hvV hvx
  have huv : u ≠ v := Ne.symm hv
  have hvalid : ∀ i, insert X u v i ∈ V := by
    intro i
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) i
    · exact hu
    · exact hvV
    · simpa only [insert,Fin.cons_succ] using hx j
  have hd := div_le_div_of_nonneg_right
    (he (Heat.Sign.append true s) _ (inserted hi hux hvx huv) hvalid)
    (powerKernel_pos Δ huv).le
  rw [factor Δ X h0 (show v ≠ 0 from fun e => hz (e ▸ hvV)),inverted_insert] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join
end
