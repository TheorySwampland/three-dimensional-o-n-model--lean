module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-mesh quadratic response is intrinsically determined wherever the restricted readings exist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s

open scoped Classical

def value (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (u a : ℝ)
    (E T : Set ℂ) (D : ι → Set ℂ) (x : H) :=
  if h : ∃ f, Measurement M x Ω u a E T D f then Window.read u a E D h.choose else 0

def form (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (u a : ℝ)
    (E T : Set ℂ) (D : ι → Set ℂ) (x : H) :=
  ‖x‖^2 * value M Ω u a E T D (ray Ω x)

theorem eq (w : Measurement M x Ω u a E T D f) :
    value M Ω u a E T D x = Window.read u a E D f := by
  have h : ∃ g, Measurement M x Ω u a E T D g := ⟨_,w⟩
  have hw := h.choose_spec
  have he (L : Finset (Finset ι)) : (sheets u a D).energy h.choose L = (sheets u a D).energy f L := by
    rw [← hw.support.energy (sheets u a D) (S := L),← w.support.energy (sheets u a D) (S := L)]
    exact hw.tested.agree w.tested w.far Finset.inter_subset_right
  rw [value,dite_eq_left h,Window.read,Window.read]
  simp only [Valuation.edge_eq,he]

theorem unit (w : Measurement M x Ω u a E T D f) : form M Ω u a E T D x = Window.read u a E D f := by
  rw [form,ray_unit w.tested.unit,w.tested.unit,one_pow,one_mul,eq w]

theorem scale (ht : 0 < t) :
    form M Ω u a E T D ((t:ℂ) • x) = t^2 * form M Ω u a E T D x := by
  by_cases hx : x = 0
  · simp [hx,form]
  have hz := smul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hx
  have he : ray Ω ((t:ℂ) • x) = ray Ω x := by
    simp only [ray,ite_eq_right hz,ite_eq_right hx,Read.Mix.direction_smul ht]
  rw [form,form,he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_pow,mul_assoc]

variable [TopologicalSpace.SeparableSpace H]

theorem affine (w : Measurement M y Ω u a E T D f) (hl : M T ≤ B)
    (hh : ∀ x, Blend.Prepared B Ω x → ∃ g, Measurement M (ray Ω x) Ω u a E T D g) :
    Affine B Ω (form M Ω u a E T D) := by
  refine ⟨fun _ _ ht => scale ht,?_⟩
  intro x y z v hx hy hz hv e
  have hΩ := w.tested.base.vacuum.unit
  have hL : algebra M (envelope u) D (index (envelope u) D T) ≤ B := by
    rwa [w.belt.algebra_eq w.chart]
  have he : Local.Four B x y z v Ω := ⟨e,Window.tested hΩ hx,Window.tested hΩ hy,
    Window.tested hΩ hz,Window.tested hΩ hv⟩
  obtain ⟨_,h₁⟩ := hh _ hx
  obtain ⟨_,h₂⟩ := hh _ hy
  obtain ⟨_,h₃⟩ := hh _ hz
  obtain ⟨_,h₄⟩ := hh _ hv
  unfold form
  rw [eq h₁,eq h₂,eq h₃,eq h₄]
  exact Window.joint (fun _ h => h.1 rfl) w.far (he.mono hΩ hL)
    h₁.tested h₁.support h₂.tested h₂.support h₃.tested h₃.support h₄.tested h₄.support _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
