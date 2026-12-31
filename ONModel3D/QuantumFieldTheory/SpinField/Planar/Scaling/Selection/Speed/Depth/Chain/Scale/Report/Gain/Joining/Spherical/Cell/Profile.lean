module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Coefficient
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row

/-! Normalize both mark coefficients by the actual reference row. Closeness to that row bounds each ratio away from zero and controls the difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference
open Response.Block (Marks High Profile)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Letter.Packet.Field (FiniteReadout Near)
open Meet.Restart.Tagged
open Low (layer)
open scoped Classical

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {U V W : Reader (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {i j : Fin 2}
    {p a b : ℝ} {s : Data Q K Δ} {hg : Reference.Generates G Q}
    {ho : Interaction.OrthogonalLaw Q} [FiniteDimensional ℝ (layer K Δ p)]

variable {Z : Fin 2 → Sphere.Row} {c : ℝ}

theorem ratio (hp : 0 ≤ p) (hr : dimK K Δ p ≤ 3) (hc : 0 < c)
    (hz : ∀ j, Marks W j (Z j)) (hz' : Color s ho (fun j => mark s hg p (hz j)))
    (hn : c ≤ ‖mark s hg p (hz 0)‖^2)
    (hU : FiniteReadout (bits ρ) U) (h : Near Q W (c/16) U) :
    ∃ x ∈ Set.Icc (1/2:ℝ) 2, ∃ X : Fin 2 → Sphere.Row, ∃ hX : ∀ j, Marks U j (X j),
      ∀ j, mark s hg p (hX j) = x • mark s hg p (hz j) := by
  choose X hX using fun j => Response.Block.marks hU.1 j
  have h₀ : 0 < ‖mark s hg p (hz 0)‖ := by
    by_contra! hh
    rw [le_antisymm hh (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)] at hn
    exact hc.not_ge hn
  obtain ⟨x,hx⟩ := Color.proportional hp hr (mark_color hU hX) hz'
    (fun j => mark_mem _) (fun j => mark_mem _) h₀
  have he := (mark_difference (hX 0) (hz 0) (hx 0) (one_smul ℝ _).symm).trans
    (Response.Block.close h (hX 0) (hz 0))
  have ha : (x-1)^2 ≤ 1/4 := by
    apply le_of_mul_le_mul_right _ hc
    exact ((mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans he).trans_eq (by ring)
  exact ⟨x,⟨by nlinarith only [ha],by nlinarith only [ha]⟩,X,hX,hx⟩

theorem profile (hp : 0 ≤ p) (hr : dimK K Δ p ≤ 3) (hc : 0 < c)
    (hz : ∀ j, Marks W j (Z j)) (hz' : Color s ho (fun j => mark s hg p (hz j)))
    (hn : c ≤ ‖mark s hg p (hz 0)‖^2) (ρ : Group3 →* Equiv.Perm A) :
    Profile Q Δ p (bits ρ) W (c/16) (1/2) 2 c⁻¹ := by
  intro U V hU hV hu hv
  obtain ⟨x,hx,X,hX,hx'⟩ := ratio hp hr hc hz hz' hn hU hu
  obtain ⟨y,hy,Y,hY,hy'⟩ := ratio hp hr hc hz hz' hn hV hv
  have hy₀ : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  refine ⟨x,hx,y,hy,fun j => ⟨X j,Y j,Z j,hX j,hY j,hz j,?_,?_,
    mark_high hp (hY j) (hz j) (hy' j)⟩⟩
  · rw [← div_eq_inv_mul,le_div_iff₀ hc]
    have hh := mark_difference (hX j) (hY j) (hx' j) (hy' j)
    rw [hz'.norm j 0] at hh
    exact (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans hh
  refine mark_high (s := s) (hg := hg) hp (hX j) (hY j) ?_
  rw [hx',hy',smul_smul,div_mul_cancel₀ _ hy₀.ne']

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
