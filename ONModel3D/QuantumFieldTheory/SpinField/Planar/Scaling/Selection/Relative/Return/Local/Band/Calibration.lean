module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Sites

/-! Full calibration for every finite radial band on one fixed
letter experiment. The probes used for different energies can vary,
but the probabilities and transition kernel do not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

open QFTInfra.Foundation (Config)
open Stress.Insertion.Radial (Good state)

variable (hi : Low.Inner v) (hf : Full (normalizedKernel Q) Δ)
    (hΔ : 0 < Δ) (hΔ' : Δ < 1)
    {k : ℕ} {x : Config 2 k} {ε : ℝ}

include hi hf hΔ hΔ'

private theorem inside_approximation (l : Fin k → Fin 2) (hx : Good x)
    (hs : ∀ i, Critical.Interaction.radius (x i) < 1/4) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ g : (↥(box N) → A) → ℝ, ‖(v.cylinder g).read v.system -
      state (magneticExtension (normalizedKernel Q)) Δ l x‖ < ε := by
  obtain ⟨f,δ,hδ,hf',hw⟩ := inside_word v l hx hs he
  obtain ⟨s⟩ := build hi hf hΔ hΔ' l (f := f) fun i => (hf' i).1
  obtain ⟨g,hg⟩ := s.product hδ
  filter_upwards [s.sites_inside (fun i => (hf' i).2),hw,hg] with N hN hw hg
  obtain ⟨G,hG⟩ := s.table N hN g
  have e : (s.expected_mem N g).toLp _ = ((v.cylinder G).vector v.system).val := by
    apply Lp.ext
    refine (s.expected_mem N g).coeFn_toLp.trans ?_
    rw [hG,Low.value_box]
    exact ((v.cylinder G).represents v.system).symm
  rw [Signal.output,e] at hg
  exact ⟨G,hw G hg⟩

private theorem outside_approximation (l : Fin k → Fin 2) (hx : Good x)
    (hs : ∀ i, Critical.Interaction.radius (x i) < 1/4) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ (S : Finset Site) (hS : Low.distant (screen N) S)
      (c : ℝ) (g : (↥S → A) → ℝ),
      ‖c • Radial.outward v.system 0 (screen N) ⟨_,(Low.support v hS g).choose_spec⟩ -
        state (magneticExtension (normalizedKernel Q)) Δ l x‖ < ε := by
  obtain ⟨f,c,δ,hδ,hf',hw⟩ := outside_word v l hx hs he
  obtain ⟨s⟩ := build hi hf hΔ hΔ' l (f := f) fun i => (hf' i).1
  obtain ⟨g,hg⟩ := s.product hδ
  filter_upwards [s.sites_outside (fun i => (hf' i).2),hg] with N hN hg
  obtain ⟨G,hG⟩ := s.table N (Finset.Subset.refl _) g
  have e : (s.expected_mem N g).toLp _ = (Low.support v hN G).choose.toLp _ :=
    MemLp.toLp_congr _ _ (EventuallyEq.of_eq hG)
  rw [Signal.output,e] at hg
  exact ⟨s.sites N,hN,c,G,hw N _ hN G hg⟩

theorem calibration {T : ℝ} (hT : 3 ≤ T) : Inner v T ∧ Outer v T := by
  let := v.system.finite T
  apply full v T hT
  intro _ k l x hx hs ε hε
  filter_upwards [inside_approximation hi hf hΔ hΔ' l hx hs hε,
    outside_approximation hi hf hΔ hΔ' l hx hs hε] with N hi' ho'
  obtain ⟨g,hg⟩ := hi'
  obtain ⟨S,hS,c,g',hg'⟩ := ho'
  refine ⟨⟨1,g,?_⟩,⟨S,hS,c,g',?_⟩⟩
  · rw [one_smul,← map_sub]
    exact ((cut Q Δ T).norm_orthogonalProjectionOnto_apply_le _).trans_lt hg
  rw [← map_smul,← map_sub]
  exact ((cut Q Δ T).norm_orthogonalProjectionOnto_apply_le _).trans_lt hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
