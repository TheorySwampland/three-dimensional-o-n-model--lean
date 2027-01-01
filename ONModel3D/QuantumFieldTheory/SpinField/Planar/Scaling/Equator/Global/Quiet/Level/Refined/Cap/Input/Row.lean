module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Charge

/-! Local approximants are available with arbitrarily small margins.
The value on the given spherical source is exactly the same for all
admissible pairs of auxiliary circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input

open Set Metric Filter
open Loop (patch)
open Loop.Ratio (radius)
open Loop.Time
open Refined.Dyadic (step Decays)
open Refined.Surface (State one)
open Refined.Reading (Ordinary)
open Cap.Window (innerForm outerForm)
open Cap.Image (Represents)
open Cap.Gap (restrict)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {U : Motion H} {K : Submodule ℂ H} {z : ℝ × ℝ} {c : ℂ}
    {t b i o δ κ s q : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

def Row (K : Submodule ℂ H) [K.HasOrthogonalProjection] (B : VonNeumannAlgebra H)
    (Ω : H) (F : H → ℝ) : Prop :=
  ∃ (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (w : H) (Z : ℕ → Cap.Row.self B),
    Represents (restrict B K) u v F w Z

structure Rows (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (M : Set ℂ → VonNeumannAlgebra H) (Ω x : H) (κ t : ℝ) (c : ℂ) (b δ i o : ℝ) : Prop where
  pair : Pair M κ c b δ i o
  front : ∀ r > o, Row K (M (ball c r)) Ω (innerForm M Ω κ (step t) c b i o)
  rear : ∀ r : ℝ, 0 < r → r < i →
    Row K (M (ball c r)).commutant Ω (outerForm M Ω κ (step t) c b i o)
  inner : innerForm M Ω κ (step t) c b i o x = one M x Ω κ (step t) (ball c b)
  outer : outerForm M Ω κ (step t) c b i o x =
    other (M (ball c b)) x Ω (one M x Ω κ (step t) (ball c b))

def Family (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∃ (K : Submodule ℂ H) (_ : K.HasOrthogonalProjection), G.vacuum ∈ K ∧
    ∀ᶠ T in atTop, ξ T ∈ K ∧ ∀ z ∈ patch, ∀ t ∈ Ioo (1:ℝ) 2, ∀ (c : ℂ) (b : ℝ),
      Target (Table.net G z) (radius z) c b → Select.Aligned (radius z) t (ball c b) →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ i o, Rows K (Table.net G z) G.vacuum (ξ T) (radius z) t c b δ i o

local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem rows (f : Reservoir.Charts P G.vacuum U K q) (d : Gap.Sector P G.vacuum U K q)
    (k : Rail.Rings P G.vacuum) (g : Read.Dyadic.Detects P G.vacuum) (m : State G x s)
    (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ) (j : Pair P κ c b δ i o)
    (ht : 0 < t) (h : Select.Aligned κ t (ball c b)) (hd : Dyadic.Decay P x G.vacuum) :
    Rows K P G.vacuum x κ t c b δ i o := by
  obtain ⟨h₁,h₂⟩ := Image.pair f d k g m hx ho j ht h
  obtain ⟨J,hJ,hj⟩ := h
  obtain ⟨hi,he⟩ := Window.readings m f.vacuum hx ho j (Dyadic.tends ht)
    (Dyadic.budget hd ht j.target.ratio hJ hj)
  refine ⟨j,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨_,w,_⟩ := d.radii c r ((j.target.positive.trans j.cuts.upper).trans hr)
    exact ⟨w.base,w.dual,h₁ r hr w.base w.dual⟩
  · intro r hr hh
    obtain ⟨_,w,_⟩ := d.radii c r hr
    have hv : Cyclic (P (ball c r)).commutant.commutant G.vacuum := by
      rw [VonNeumannAlgebra.commutant_commutant]
      exact w.base
    exact ⟨w.dual,hv,h₂ r hh w.dual hv⟩
  · rw [innerForm,Window.form,Window.mass_unit hx]
    exact hi.symm
  rw [outerForm,Window.form,Window.mass_unit hx]
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input
end
