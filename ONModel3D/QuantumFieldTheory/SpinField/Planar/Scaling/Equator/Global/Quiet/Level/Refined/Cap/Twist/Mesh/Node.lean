module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Mass
import Mathlib.Tactic.Ring

/-! Conversion from the measured four-corner expression to the
vacuum-subtracted homogeneous fee. The remote arm is joined to
the common part first, and the new arm is the observer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open Twist.Fan (Panel before after)
open Cap.Local (ray)

variable {a w : ℝ} {U : Set ℂ}

local notation "E₀" => before p q a V
local notation "E₁" => after p q a w U
local notation "K" => (E₀ ∩ E₁)
local notation "A" => (E₀ \ closure E₁)
local notation "B" => (E₁ \ closure E₀)

/-- Vacuum-subtracted fee of the actual three open sets. -/
def node (M : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (p q a w : ℝ) (U V : Set ℂ) : H → ℝ :=
  let D := before p q a V
  let E := after p q a w U
  Price.center (Blend.fee (M (D ∩ E)) (M (D \ closure E)) (M (E \ closure D)) Ω) Ω

theorem triple (m : Seamless M) (h : Panel p q u a w U V) :
    Form.Triple (M K) (M A) (M B) := by
  have hb : Bornology.IsBounded (E₀ ∪ E₁) := isBounded_ball.subset h.bounded
  have hd := hb.subset subset_union_left
  have he := hb.subset subset_union_right
  exact ⟨m.planar.matrix _ (h.old.1.inter h.new.1) (hd.subset inter_subset_left),
    m.planar.matrix _ (h.old.1.sdiff isClosed_closure) (hd.subset sdiff_subset),
    m.planar.matrix _ (h.new.1.sdiff isClosed_closure) (he.subset sdiff_subset),
    m.planar.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.2)),
    m.planar.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.1)),
    m.planar.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.1))⟩

theorem contains (m : Seamless M) (hi : E₀ ∪ E₁ ⊆ E) :
    join (join (M K) (M A)) (M B) ≤ M E :=
  join_le.mpr ⟨join_le.mpr ⟨m.planar.isotone (inter_subset_left.trans
    (subset_union_left.trans hi)),m.planar.isotone (sdiff_subset.trans
    (subset_union_left.trans hi))⟩,m.planar.isotone (sdiff_subset.trans
    (subset_union_right.trans hi))⟩

theorem value (m : Seamless M) (h : Panel p q u a w U V) (hΩ : ‖Ω‖ = 1) (x : H) :
    node M Ω p q a w U V x =
      ‖x‖^2 * Section.charge M (ray Ω x) Ω K B A := by
  have hb : Bornology.IsBounded (E₀ ∪ E₁) := isBounded_ball.subset h.bounded
  have hd : Bornology.IsBounded K := hb.subset (inter_subset_left.trans subset_union_left)
  have he : Bornology.IsBounded A := hb.subset (sdiff_subset.trans subset_union_left)
  have hf : Bornology.IsBounded B := hb.subset (sdiff_subset.trans subset_union_right)
  have ho : IsOpen K := h.old.1.inter h.new.1
  have ht : IsOpen A := h.old.1.sdiff isClosed_closure
  have hs : IsOpen B := h.new.1.sdiff isClosed_closure
  have h₁ := Piece.union m ho ht hd he
  have h₂ := Piece.union m ho hs hd hf
  have h₃ : M (K ∪ B ∪ A) = join (join (M K) (M A)) (M B) := by
    rw [union_right_comm,Piece.union m (ho.union ht) hs (hd.union he) hf,h₁]
  have hr := Local.ray_spec hΩ x
  rw [node,Price.center,Blend.fee,hr.cut]
  simp only [Section.charge,Blend.fee,Form.conditional,Form.information,Read.Mix.direction_unit hr.unit,
    Read.Mix.direction_unit hΩ,hΩ,hr.unit,one_pow,one_mul,h₁,h₂,h₃,Blend.vacuum_reading _ hΩ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
