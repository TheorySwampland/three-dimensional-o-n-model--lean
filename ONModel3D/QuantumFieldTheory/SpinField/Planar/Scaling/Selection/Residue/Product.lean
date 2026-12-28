module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Coefficient
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Two finite coefficient limits for the actual reference arc. A bounded
multiplier on a series of order m contributes only through its constant
part at order m. In a product of a field with a velocity, the missing
velocity coefficient can instead be suppressed by a zero field value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {σ E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {l : Filter σ} {m k : ℕ}

private theorem tendsto_apply {A : σ → E →L[ℝ] T} {u : σ → E}
    {B : E →L[ℝ] T} {v : E} (hA : Tendsto A l (𝓝 B)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun s => A s (u s)) l (𝓝 (B v)) :=
  ((continuous_fst.clm_apply continuous_snd :
    Continuous fun x : (E →L[ℝ] T) × E => x.1 x.2).tendsto (B, v)).comp (hA.prodMk_nhds hu)

/-- Only the constant part of the secant operator must have a limit. -/
structure Multiplier (l : Filter σ) (m : ℕ) (A : σ → ℕ → E →L[ℝ] T)
    (B : E →L[ℝ] T) : Prop where
  constant : Tendsto (fun s => A s 0) l (𝓝 B)
  bounded : ∀ j, 0 < j → j ≤ m → IsBoundedUnder (· ≤ ·) l (fun s => ‖A s j‖)

theorem Multiplier.product {A : σ → ℕ → E →L[ℝ] T} {B : E →L[ℝ] T}
    {u : σ → ℕ → E} {f : ℕ → E} (h : Multiplier l m A B)
    (hu : ∀ i ≤ m, Tendsto (fun s => u s i) l (𝓝 (f i)))
    (hf : ∀ i < m, f i = 0) (hk : k ≤ m) :
    Tendsto (fun s => coeffApply (A s) (u s) k) l (𝓝 (B (f k))) := by
  have hz : (∑ j ∈ Finset.range (k + 1), if j = 0 then B (f k) else 0) = B (f k) := by
    simp
  rw [← hz]
  apply tendsto_finsetSum
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases h0 : j = 0
  · subst j
    rw [ite_eq_left rfl, Nat.sub_zero]
    exact tendsto_apply h.constant (hu k hk)
  rw [ite_eq_right h0]
  have he := hu (k-j) (by omega)
  rw [hf _ (by omega)] at he
  exact he.op_zero_isBoundedUnder_le (h.bounded j (by omega) (by omega))
    (fun x L => L x) (fun x L => (L.le_opNorm x).trans_eq (mul_comm _ _))

/-- At degree m the two extreme summands require different arguments.
The velocity has zero constant term. Its last coefficient may be merely
bounded when the limiting field has zero constant term. -/
theorem velocity_product {A : σ → ℕ → E →L[ℝ] T} {B : ℕ → E →L[ℝ] T}
    {u : σ → ℕ → E} {v : ℕ → E}
    (hA : ∀ i < m, Tendsto (fun s => A s i) l (𝓝 (B i)))
    (hu : ∀ i < m, Tendsto (fun s => u s i) l (𝓝 (v i)))
    (hub : IsBoundedUnder (· ≤ ·) l (fun s => ‖u s m‖))
    (h0 : ∀ s, u s 0 = 0) (hv : v 0 = 0) (hm : 0 < m)
    (hk : k ≤ m) (hb : k = m → B 0 = 0) :
    Tendsto (fun s => coeffApply (A s) (u s) k) l (𝓝 (coeffApply B v k)) := by
  apply tendsto_finsetSum
  intro j hj
  rw [Finset.mem_range] at hj
  rcases eq_or_ne j k with rfl | hne
  · simp only [Nat.sub_self, h0, hv, map_zero]
    exact tendsto_const_nhds
  rcases eq_or_ne (k - j) m with he | he
  · have hj0 : j = 0 := by omega
    have hb0 := hb (by omega)
    rw [hj0, hb0, zero_apply]
    rw [hj0] at he
    simp only [he]
    have ht := hA 0 hm
    rw [hb0] at ht
    exact ht.op_zero_isBoundedUnder_le hub (fun L x => L x) (fun L x => L.le_opNorm x)
  exact tendsto_apply (hA j (by omega)) (hu _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
