module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arbitrary initial coarse charge, tested on a signed pair.
The full-sector cost uses only the fixed enclosing algebra and
the ordinary size of the centered test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First

open Set Metric
open Refined.Piece (Edge edge amount Price)
open Refined.Clearance (Family Fine)
open Cap.Twist.Packet (east north supports Grid Shape)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open scoped ENNReal

variable {s w r A C : ℝ} {p c z : ℂ} {N S T O : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {B : VonNeumannAlgebra H}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace

variable {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {U : Motion H} {ε : ℝ}
    {x₀ z₀ : Bool → H} {c₀ : Bool → ℝ}

theorem relation (m : Seamless M) (h : Shape K s N S T) (hs : 0 < s)
    (hi : N ∪ S ∪ T ⊆ O) (hl : M O ≤ B) (hΩ : ‖Ω‖ = 1) :
    Form.Triple (M N) (M T) (M S) ∧ join (join (M N) (M T)) (M S) ≤ B ∧
    ∀ x : H, ‖x‖ = 1 → Section.charge M x Ω N S T =
      Blend.fee (M N) (M T) (M S) Ω x - Blend.fee (M N) (M T) (M S) Ω Ω := by
  have h₁ := Piece.union m h.base h.first h.bound₀ h.bound₁
  have h₂ := Piece.union m h.base h.last h.bound₀ h.bound₂
  have h₃ : M (N ∪ S ∪ T) = join (join (M N) (M T)) (M S) := by
    rw [union_right_comm,Piece.union m (h.base.union h.last) h.first
      (h.bound₀.union h.bound₂) h.bound₁,h₂]
  refine ⟨⟨m.planar.matrix _ h.base h.bound₀,m.planar.matrix _ h.last h.bound₂,
    m.planar.matrix _ h.first h.bound₁,m.planar.locality h.disjoint₂,m.planar.locality h.disjoint₁,
    m.planar.locality (h.disjoint hs).symm⟩,
    h₃.ge.trans ((m.planar.isotone hi).trans hl),fun x hx => ?_⟩
  simp only [Section.charge,Blend.fee,Form.conditional,Form.information,
    Read.Mix.direction_unit hx,Read.Mix.direction_unit hΩ,hx,hΩ,one_pow,one_mul,h₁,h₂,h₃,
    Blend.vacuum_reading _ hΩ]
  ring

def rate (A : ℝ) := 2*(162*(A+8)*Projection.budget 31)

theorem rate_nonneg (h : 0 ≤ A) : 0 ≤ rate A :=
  mul_nonneg zero_le_two (mul_nonneg (by positivity) (Projection.budget_nonneg _))

theorem charge [TopologicalSpace.SeparableSpace H] (m : Seamless M)
    (h : Shape K s N S T) (hs : 0 < s) (hi : N ∪ S ∪ T ⊆ O)
    (hl : M O ≤ B) (hΩ : ‖Ω‖ = 1) (hb : conjugate U B = B) (hv : U Ω = Ω)
    (hm : ∀ E, conjugate U (M E) = M E) (g : Blend.Growth B Ω (M N) (M T) (M S) A 30)
    (hA : 0 ≤ A) (c₀ : Bool → ℝ) (hp : ∀ i, Quarter.Pairs u v (x₀ i) (z₀ i) 1)
    (hx : ∀ i, ‖x₀ i‖ = 1) :
    |∑ i, c₀ i * Section.charge M (x₀ i) Ω N S T| ≤ rate A * ‖Signal.total c₀ z₀‖ := by
  obtain ⟨h₁,h₂,h₃⟩ := relation m h hs hi hl hΩ
  obtain ⟨w,hw,he⟩ := Match.conditional u v hΩ g hA h₁ h₂
  have hf (i : Bool) : Blend.fee (M N) (M T) (M S) Ω (U (x₀ i)) =
      Blend.fee (M N) (M T) (M S) Ω (x₀ i) := by
    have hh := h₃ _ ((U.norm_map _).trans (hx i))
    have hf : Decay.Flip M Ω (x₀ i) (U (x₀ i)) := ⟨U,hv,rfl,hm⟩
    rw [hf.charge (hx i),h₃ _ (hx i)] at hh
    exact (sub_left_inj.mp hh).symm
  simp_rw [fun i => h₃ _ (hx i)]
  rw [Signal.centered c₀ hp hx hΩ hv hb he hf]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    ((mul_le_mul hw (Lever.center_bound hΩ U _) (norm_nonneg _)
      ((norm_nonneg _).trans hw)).trans_eq ?_))
  change (162*(A+8)*Projection.budget 31) * (2 * ‖Signal.total c₀ z₀‖) = _
  unfold rate
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
