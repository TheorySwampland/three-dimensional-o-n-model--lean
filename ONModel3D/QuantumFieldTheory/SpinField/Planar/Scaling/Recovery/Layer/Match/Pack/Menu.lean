module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Sequence

/-! All auxiliary tests are fixed once. For any visit converging
to the specified conformal law in box units, the whole collection
eventually passes the calibration check at all sites and in all
free testing graphs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory Critical Filter Scaling StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress (ConformalLaw)
open Stair (Region Accurate)
open Letter.Bump (mesh)
open NonGaussian (betaChi)

variable {ν : State} {μ : FieldLaw 2} {ψ : RealTest} {c : Spacing}
  {α C K A B Δ t : ℝ}

theorem menu (r : Rates ν K A B) (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hc : ConformalLaw μ Δ) (hp : Probe (μ.map (fun ω => c.val • ω)) ψ)
    (htp : 0 < t) (htb : t ≤ 1) :
    ∃ n : ℕ, ∃ g : ↥(box n) → RealTest, (∀ d x, 3/8 < ‖x‖ → g d x = 0) ∧
      ∀ {F : Filter ℕ} {L : ℕ → ℕ} {S : LatticeFamily}, IsRawField S →
      Tendsto L F atTop →
      HasFieldLimit F (fun i => law ν S (boxUnit a.free) (mesh (L i)))
        (μ.map (fun ω => c.val • ω)) →
      ∀ᶠ i in F, ∀ π o v, Region π o (L i) v → Accurate ν π o (L i) g v t := by
  obtain ⟨n,u,_,_,h⟩ := accurate r a ht htp htb
  let s : Spacing := ⟨limit n u,limit_pos n u⟩
  have hb : s.val ≤ limit n u := le_rfl
  let g := auxiliary n Δ s ψ
  refine ⟨n,g,margin hp.interior hp.nonneg hb Δ,?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
