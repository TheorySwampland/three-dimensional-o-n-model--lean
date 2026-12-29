module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Sequence

/-! The whole auxiliary grid is carried by the signed permutations,
and every test in it is calibrated at each terminal revisit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open MeasureTheory Critical Filter Scaling StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress (ConformalLaw)
open Layer.Match Layer.Match.Pack
open Layer.Match.Stair (Region Accurate)
open Letter.Bump (mesh)
open NonGaussian (betaChi)

variable {ν : State} {μ : FieldLaw 2} {ψ : RealTest} {c : Spacing}
  {α C K A B Δ t : ℝ}

theorem menu (r : Rates ν K A B) (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hc : ConformalLaw μ Δ) (hp : Probe (μ.map (fun ω => c.val • ω)) ψ)
    (hi : Invariant ψ) (htp : 0 < t) (htb : t ≤ 1) :
    ∃ n : ℕ, ∃ g : ↥(box n) → RealTest, Arranged g ∧ (∀ d x, 3/8 < ‖x‖ → g d x = 0) ∧
      ∀ {F : Filter ℕ} {L : ℕ → ℕ} {S : LatticeFamily}, IsRawField S →
      Tendsto L F atTop →
      HasFieldLimit F (fun i => law ν S (boxUnit a.free) (mesh (L i)))
        (μ.map (fun ω => c.val • ω)) →
      ∀ᶠ i in F, ∀ π o v, Region π o (L i) v → Accurate ν π o (L i) g v t := by
  obtain ⟨n,u,_,_,h⟩ := Pack.accurate r a ht htp htb
  let s : Spacing := ⟨limit n u,limit_pos n u⟩
  have hb : s.val ≤ limit n u := le_rfl
  let g := auxiliary n Δ s ψ
  refine ⟨n,g,arranged hi n Δ s,margin hp.interior hp.nonneg hb Δ,?_⟩
  intro F L S hS hL hv
  have hh (d : ↥(box n)) : ∀ᶠ i in F, UnitVariance ν (L i) (g d) t :=
    unit_variance a.free hS (interior hp.interior hp.nonneg hb Δ d) htp hv
      ((auxiliary_second hc hp.compact c.val n s d).trans hp.normalized)
  have hw : Tendsto (fun i => (width (L i):ℝ)) F atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i => show L i ≤ width (L i) by unfold width; omega) hL)
  filter_upwards [hw.eventually_ge_atTop (1/s.val),Filter.eventually_all.mpr hh] with i hi hi'
  exact h (grid_card n) (arrangement s.property hb) ((div_le_iff₀ s.property).mp hi)
    (fun d => placed hp.interior hp.nonneg Δ s (grid n d)) hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
