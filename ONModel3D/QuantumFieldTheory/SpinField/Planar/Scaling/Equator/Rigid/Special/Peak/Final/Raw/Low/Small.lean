module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Permit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer the normalized difference bound to the full moving
curvature range in each sufficiently deep lattice visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Raw.Radial (Data)
open Peak (Sample)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B J D E Y Z k V γ δ C₀ : ℝ} {m : ℕ} {z : Sample}

def Small (s : Scene hν hS hp) (r : Rates) (γ : ℝ) :=
  ∃ U : Set (FieldLaw 2), IsOpen U ∧ s.F ⊆ U ∧
    ∃ V > (0:ℝ), ∃ N : ℝ, ∃ η > (0:ℝ), ∀ z : Sample, s.Valid z →
      (∀ t ∈ Icc z.L z.R, series ν S p t ∈ U) → N ≤ z.depth → z.ν ≤ η →
      ∀ t ∈ Ioc (0:ℝ) 1,
        let x := γ*s.depth z.L z.R z.j
        let f := s.diff r z.L z.R z.j t
        ∀ σ ∈ Icc (exp (-x)) 1, ∀ τ ∈ Icc (exp (-x)) σ, σ/2 ≤ τ →
          |f σ/σ - f τ/τ| ≤ V*s.size z^2*σ^(3/4:ℝ)

theorem small (ha : Final.Moment.MixedAt s) (hb : Final.Moment.Short s)
    (hc : Final.Moment.TrimControl s) : s.Uniform (Small s) := by
  obtain ⟨δ,hδ,C₀,h₀,U,hu,hf,h⟩ := supply ha hb hc
  refine ⟨δ,⟨hδ.1,hδ.2.trans (by norm_num)⟩,C₀,h₀,?_⟩
  intro r hr
  obtain ⟨C,K,ε,Y,Z,D,J,B,V,m,hV,hε,hv,N,ξ,hξ,h⟩ := h r hr
  filter_upwards [permits hδ.2 h₀ hr] with γ hg
  obtain ⟨η,hη,L,hl⟩ := hg.2.2
  refine ⟨U,hu,hf,V,hV,max N L,min ξ η,lt_min hξ hη,?_⟩
  intro z hz hO hn hζ t ht x f σ hσ τ hτ hp
  obtain ⟨hN,hL⟩ := max_le_iff.mp hn
  obtain ⟨hξ,hη⟩ := le_min_iff.mp hζ
  obtain ⟨hn,h₁,h₂⟩ := h z hz hO hN hξ
  have hh := fun {σ : ℝ} => access hδ.2 hr hg.2.1 (hl z hz hL hη) hn h₁ (t := t) (σ := σ) ⟨ht.1.le,ht.2⟩
  have h₃ := hv (d := visit s r z t σ (exp (-(s.depth z.L z.R z.j))))
    (τ := τ) (ε := ε) (a := s.size z) (M := r.b_f*s.depth z.L z.R z.j/100)
    hσ.2 hp hτ.2 (hh hσ) (hh (σ := τ) ⟨hτ.1,hτ.2.trans hσ.2⟩) h₂ hε
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
