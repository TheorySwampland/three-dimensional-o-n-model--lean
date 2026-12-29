module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Perturbation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average.Support
import Mathlib.Tactic.Positivity

/-! At a single large radius the same two marker parameters suffice
for both the interior and exterior tables. There is no dependence
on the later choice of the channel width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter Recovery.Layer.Match
open Stress.Insertion.Radial (Good state)
open QFTInfra.Foundation (Config)
open scoped Topology Classical RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {μ : FieldLaw 2} {ψ : RealTest} {ε : ℝ} {n : ℕ} {x : Config 2 n}

def Captured {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} (v : Model Q Δ m A) (N : ℕ) (ε : ℝ) (w : band Q Δ) : Prop :=
  let := v.system.finite 3
  (∃ (c : ℝ) (f : (↥(box N) → A) → ℝ),
    ‖c • (band Q Δ).orthogonalProjectionOnto ((v.cylinder f).read v.system) - w‖ < ε) ∧
  (∃ (T : Finset Site) (ht : distant (Model.ball N) T) (c : ℝ) (g : (↥T → A) → ℝ),
    ‖c • (band Q Δ).orthogonalProjectionOnto
      (Radial.outward v.system 0 (Model.ball N) ⟨_,(support v ht g).choose_spec⟩) - w‖ < ε)

def Uniform (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (N : ℕ)
    (ξ τ ε : ℝ) (w : band Q Δ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} (v : Model Q Δ m (A × Tag.Bits)),
      Marked Q v.W ψ e.val ξ τ → Captured v N ε w

theorem capture (hp : Pack.Probe μ ψ) (e : Tag.Gain)
    (l : Fin n → Fin 2) (hx : Good x) (hs : ∀ i, Critical.Interaction.radius (x i) < 1/4)
    (he : 0 < ε) :
    let := s.finite 3
    ∀ᶠ N in atTop, ∀ᶠ ξ in 𝓝[>] 0, ∀ᶠ τ in 𝓝[>] 0,
      Uniform Q Δ ψ e N ξ τ ε ((band Q Δ).orthogonalProjectionOnto
        (state (magneticExtension (normalizedKernel Q)) Δ l x)) := by
  intro _
  filter_upwards [Window.inner s hp l hx hs (half_pos he),
    Window.outer s hp l hx hs (half_pos he)] with N hi ho
  obtain ⟨i,hi,hi',f,hf,hu⟩ := hi
  obtain ⟨j,hj,hj',g,hg,d,hv⟩ := ho
  let c := ((Model.ball N).val^Δ / (∫ y, ψ y))^n
  filter_upwards [marker s hp.compact l i hi e (by positivity : 0 < ε/2/(‖c‖+1)),
    marker s hp.compact l j hj e (by positivity : 0 < ε/2/(‖d‖+1))] with ξ hi ho
  filter_upwards [hi,ho] with τ hi ho
  intro A _ _ _ _ m v hm
  obtain ⟨a,ha⟩ := hi v.W hm (box N) hi'
  obtain ⟨b,hb⟩ := ho v.W hm (Finset.univ.image j) (fun k =>
    Finset.mem_image_of_mem j (Finset.mem_univ k))
  refine ⟨⟨c,a,?_⟩,⟨_,hj',d,b,?_⟩⟩
  · exact perturb s _ (Radial.inward_norm s 0 _) f ((v.cylinder a).mem _ 2)
      hf ((v.cylinder a).vector v.system).property hu ha
  exact perturb s _ (Radial.outward_norm s 0 _) g (support v hj' b).choose
    hg (support v hj' b).choose_spec hv hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
