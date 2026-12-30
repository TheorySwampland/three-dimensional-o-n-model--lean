module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Terminal
import Mathlib.Tactic.Positivity

/-! Represent a family of scalar homogeneous coefficients by a
single measurable table coefficient. Only pointwise measurability on
fixed arguments and a uniform operator norm bound are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology

variable {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {i : ℕ}

abbrev space (Λ : Ω → ℝ) (hΛ : ∀ t, 0 ≤ Λ t) (hm : Measurable Λ) :=
  Table.space Λ hΛ hm

theorem read_apply (Λ : Ω → ℝ) (hΛ : ∀ t, 0 ≤ Λ t) (hm : Measurable Λ)
    (t : Ω) (p : Coeff X (Table.Map Ω) i) (x : Fin i → X) :
    ((space Λ hΛ hm).degree X i).read t p x = p x t := rfl

theorem represent {p : Ω → Coeff X ℝ i} (hm : ∀ x, Measurable fun t => p t x)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ t, ‖p t‖ ≤ K) :
    ∃ v : Coeff X (Table.Map Ω) i, ‖v‖ ≤ K ∧ ∀ x t, v x t = p t x := by
  let f := fun x : Fin i → X => Table.ofBound (fun t => p t x) (hm x) (K * ∏ j, ‖x j‖)
    fun t => (p t).le_of_opNorm_le (h t) x
  have ha (x : Fin i → X) (j) (a b : X) :
      f (Function.update x j (a+b)) = f (Function.update x j a) + f (Function.update x j b) :=
    Table.ext fun t => (p t).map_update_add x j a b
  have hs (x : Fin i → X) (j) (c : ℝ) (a : X) :
      f (Function.update x j (c • a)) = c • f (Function.update x j a) :=
    Table.ext fun t => (p t).map_update_smul x j c a
  let L : MultilinearMap (RingHom.id ℝ) (fun _ : Fin i => X) (Table.Map Ω) :=
    MultilinearMap.mk' f ha hs
  have hb (x) : ‖L x‖ ≤ K * ∏ j, ‖x j‖ :=
    (Table.norm_le (by positivity)).mpr fun t => (p t).le_of_opNorm_le (h t) x
  exact ⟨L.mkContinuous K hb,ContinuousMultilinearMap.opNorm_le_bound hK hb,fun _ _ => rfl⟩

theorem represent_on (Λ : Ω → ℝ) (hΛ : ∀ t, 0 ≤ Λ t) (hm : Measurable Λ)
    (p : Ω → Coeff X ℝ i) (s : Set Ω)
    (hp : ∀ x, Measurable (s.indicator fun t => p t x))
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ t ∈ s, ‖p t‖ ≤ K) :
    ∃ v : Coeff X (Table.Map Ω) i, ∀ t, ((space Λ hΛ hm).degree X i).read t v =
      s.indicator p t := by
  classical
  have hf (x) : Measurable fun t => (s.indicator p t) x := by
    have he : (fun t => (s.indicator p t) x) = s.indicator (fun t => p t x) := by
      funext t
      by_cases ht : t ∈ s
      · simp only [Set.indicator_of_mem ht]
      · simp only [Set.indicator_of_notMem ht,_root_.zero_apply]
    rw [he]
    exact hp x
  obtain ⟨v,_,hv⟩ := represent hf hK fun t => by
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
      exact h t ht
    · rw [Set.indicator_of_notMem ht,norm_zero]
      exact hK
  exact ⟨v,fun t => ContinuousMultilinearMap.ext fun x => hv x t⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
