module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Selection

/-! Transfer the routed trial to the reselected first frame. Its loss depends only on the period and length, which remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

open Chain.Lookup.Symmetry.Interval.Leg (RoutedTrial SelectedTrial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 2400000
set_option maxRecDepth 6144
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem selected_priced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      l.Projected ∧ 64 ≤ l.R.val*l.A ∧
      l.Allows (fun a => ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) ε₀, ∀ η > (0:ℝ),
        ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ w : CutWidths a.a σ, SelectedTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) a w.outer ε η σ) := by
  intro Δ s inst
  obtain ⟨n,m,hn,e,u,l,_,hl,hspan,htrial⟩ := trial_at_guard hν hS hp hw hQ
  obtain ⟨ε₀,hε₀,hchoose⟩ := choose_tolerance hν hS hp hw
  refine ⟨n,m,hn,e,u,l,hl,hspan,Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ f _ _ _ => ⟨ε₀,hε₀,?_⟩⟩
  intro ε hε η hη
  have hc : CanChoose ν S p ε := by
    intro A _ _ _ _ P j r v y hP hy
    exact hchoose (v := v) hP (hy.trans hε.2)
  filter_upwards [htrial ε hε.1 η hη] with σ hs
  obtain ⟨⟨w,θ,ht,hθ,hℓ⟩,hr⟩ := hs
  let a := {l with first := f}
  have hp' : a.Projected := hl
  have he : a.first.frame.ratio.val = l.first.frame.ratio.val := by
    change a.first.frame.period ^ a.first.frame.long = l.first.frame.period ^ l.first.frame.long
    rw [a.first.period,a.first.long,l.first.period,l.first.long]
  have hw' : loss a.first.frame θ.val ≤ σ := by
    unfold loss at hℓ ⊢
    rw [he]
    exact hℓ
  exact ⟨w,RoutedTrial.select a hc hp' ht hθ hw' hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
