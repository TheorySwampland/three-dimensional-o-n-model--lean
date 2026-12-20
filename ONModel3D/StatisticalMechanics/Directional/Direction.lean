module

public import ONModel3D.Definition
public import ONModel3D.StatisticalMechanics.Directional.Signs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite direction law of ising-ii/random.md, lines 36–42. A signed
coordinate and a cube vertex are separate labels even in dimension one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open scoped InnerProductSpace

variable {N : ℕ+}

abbrev Dir (N : ℕ+) := (Fin N × Bool) ⊕ (Fin N → Bool)

def axis (i : Fin N) (b : Bool) : Spin N :=
  ⟨EuclideanSpace.single i (sign b), by cases b <;>
    simp [EuclideanSpace.single,PiLp.norm_single,sign]⟩

def vertex (ω : Fin N → Bool) : Spin N :=
  ⟨WithLp.toLp 2 fun i => sign (ω i) / Real.sqrt N.val, by
    apply mem_sphere_zero_iff_norm.mpr
    have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (sign (ω i)/Real.sqrt N.val)^2) = 1^2
    simp [div_pow,sign_sq,Real.sq_sqrt hn.le,hn.ne']⟩

def dir : Dir N → Spin N
  | .inl (i,b) => axis i b
  | .inr ω => vertex ω

def freq : Dir N → ℝ
  | .inl _ => 1 / ((N.val:ℝ)*(N.val+2))
  | .inr _ => N.val / (((N.val:ℝ)+2) * Fintype.card (Fin N → Bool))

theorem freq_pos (a : Dir N) : 0 < freq a := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hω : 0 < (Fintype.card (Fin N → Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  cases a <;> simp only [freq] <;> positivity

theorem sum_freq (N : ℕ+) : ∑ a : Dir N, freq a = 1 := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hω : 0 < (Fintype.card (Fin N → Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_sum_type]
  simp only [freq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem axis_apply (k : Fin N) (b : Bool) (i : Fin N) :
    (axis k b).val i = if i = k then sign b else 0 := PiLp.single_apply 2 ℝ _ _ _

theorem axis_inner (k : Fin N) (b : Bool) (s : Spin N) :
    ⟪(axis k b).val,s.val⟫_ℝ = sign b * s.val k := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem vertex_apply (ω : Fin N → Bool) (i : Fin N) :
    (vertex ω).val i = sign (ω i) / Real.sqrt N.val := rfl

theorem vertex_inner (ω : Fin N → Bool) (s : Spin N) :
    ⟪(vertex ω).val,s.val⟫_ℝ = (∑ i, sign (ω i) * s.val i) / Real.sqrt N.val := by
  rw [PiLp.inner_apply,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply,vertex_apply]; ring

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
