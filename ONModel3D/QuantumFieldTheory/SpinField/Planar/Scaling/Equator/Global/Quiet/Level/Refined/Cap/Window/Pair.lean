module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Common

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Reading
import Mathlib.Tactic.Linarith

/-! A single physical partition can carry four further vectors
whose conditional information is finite only in the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric Filter
open Refined.Cell (envelope)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Cap.Local (ray ray_spec Four Values)
open Refined.Reading (Ordinary)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y u v w Ω : H}
    {κ s a b δ i o : ℝ} {c : ℂ} {step : ℕ → ℝ} {E T : Set ℂ}

def Sample (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ) (E T : Set ℂ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ),
    Measurement M x Ω κ a E T D f ∧ r = read κ a E D f

def Joint (M : Set ℂ → VonNeumannAlgebra H) (x y u v Ω : H) (κ a : ℝ) (E T : Set ℂ) (r : Values) : Prop :=
  Sample M (ray Ω x) Ω κ a E T r.1 ∧ Sample M (ray Ω y) Ω κ a E T r.2.1 ∧
  Sample M (ray Ω u) Ω κ a E T r.2.2.1 ∧ Sample M (ray Ω v) Ω κ a E T r.2.2.2 ∧
  ‖x‖^2*r.1 + ‖y‖^2*r.2.1 = ‖u‖^2*r.2.2.1 + ‖v‖^2*r.2.2.2

variable [TopologicalSpace.SeparableSpace H]

theorem samples {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ}
    (m : Cap.Partition M w Ω κ a D f) (he : Cell.Resolves (envelope κ) D E)
    (ht : Cell.Resolves (envelope κ) D T) (h : Margin E T a) (hΩ : Atoms M Ω T (a/8))
    (hx : Atoms M (ray Ω x) T (a/8)) (hy : Atoms M (ray Ω y) T (a/8))
    (hu : Atoms M (ray Ω u) T (a/8)) (hv : Atoms M (ray Ω v) T (a/8))
    (e : Four (M T) x y u v Ω) : ∃ r, Joint M x y u v Ω κ a E T r := by
  have hr := ray_spec m.tested.base.vacuum.unit
  obtain ⟨j,hj⟩ := fit m he ht h (hr x).unit hx hΩ
  obtain ⟨k,hk⟩ := fit m he ht h (hr y).unit hy hΩ
  obtain ⟨l,hl⟩ := fit m he ht h (hr u).unit hu hΩ
  obtain ⟨n,hn⟩ := fit m he ht h (hr v).unit hv hΩ
  rw [← ht.algebra_eq m.chart] at e
  refine ⟨(_,_,_,_),⟨ι,inferInstance,inferInstance,D,j,hj,rfl⟩,
    ⟨ι,inferInstance,inferInstance,D,k,hk,rfl⟩,⟨ι,inferInstance,inferInstance,D,l,hl,rfl⟩,
    ⟨ι,inferInstance,inferInstance,D,n,hn,rfl⟩,?_⟩
  exact joint (fun _ h => h.1 rfl) hj.toPanel.far e hj.tested hj.support hk.tested hk.support
    hl.tested hl.support hn.tested hn.support _

local notation "P" => placed (planeNet G.net) s

theorem sequence (h : State G w s) (hΩ : ‖G.vacuum‖ = 1) (hw : ‖w‖ = 1)
    (ho : Ordinary P w G.vacuum κ) (g : Pair P κ c b δ i o)
    (hs : Tendsto step atTop (𝓝[>] 0))
    (hx : Plan P (ray G.vacuum x) G.vacuum κ step (ball c b) (ring c i o))
    (hy : Plan P (ray G.vacuum y) G.vacuum κ step (ball c b) (ring c i o))
    (hu : Plan P (ray G.vacuum u) G.vacuum κ step (ball c b) (ring c i o))
    (hv : Plan P (ray G.vacuum v) G.vacuum κ step (ball c b) (ring c i o))
    (e : Four (P (ring c i o)) x y u v G.vacuum) :
    ∃ r : ℕ → Values, ∀ᶠ n in atTop, Joint P x y u v G.vacuum κ (step n) (ball c b) (ring c i o) (r n) := by
  obtain ⟨z,hz⟩ := values h hΩ hw ho g hs
  let r n := if hh : ∃ y', Joint P x y u v G.vacuum κ (step n) (ball c b) (ring c i o) y'
    then hh.choose else (0:Values)
  refine ⟨r,?_⟩
  filter_upwards [hz,hx.atoms,hy.atoms,hu.atoms,hv.atoms] with n hn h₁ h₂ h₃ h₄
  obtain ⟨ι,_,_,D,f,m,_⟩ := hn
  have hh := samples m.mesh m.disk m.belt m.margin (detected (Reading.Detects.placed h.vacuum h.scale)
    _ (by linarith only [m.mesh.step])) h₁ h₂ h₃ h₄ e
  unfold r
  rw [dite_eq_left hh]
  exact hh.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
