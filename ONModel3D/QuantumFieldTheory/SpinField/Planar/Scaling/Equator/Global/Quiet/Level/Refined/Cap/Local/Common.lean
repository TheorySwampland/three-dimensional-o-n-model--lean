module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Fit

/-! Four simultaneous samples with the local identities on both
sides. The radii bounding the supports may vary with the grid. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Set Metric Filter
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Cell (envelope Dilates)
open Refined.Surface (Sample)
open Belt (Display)
open Loop.Time
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y u v Ω : H}
    {κ s a i b o : ℝ} {c : ℂ} {τ : ℕ → ℝ} {V : Filter Light.Index}

abbrev Values := ℝ × ℝ × ℝ × ℝ

def Common (M : Set ℂ → VonNeumannAlgebra H) (x y u v Ω : H) (κ : ℝ) (c : ℂ) (b a : ℝ)
    (r : Values) : Prop :=
  Sample M (ray Ω x) Ω κ a (ball c b) r.1 ∧ Sample M (ray Ω y) Ω κ a (ball c b) r.2.1 ∧
  Sample M (ray Ω u) Ω κ a (ball c b) r.2.2.1 ∧ Sample M (ray Ω v) Ω κ a (ball c b) r.2.2.2 ∧
  ∃ i o, Pair M κ c b a i o ∧
    (Four (M (ball c o)) x y u v Ω → ‖x‖^2*r.1 + ‖y‖^2*r.2.1 = ‖u‖^2*r.2.2.1 + ‖v‖^2*r.2.2.2) ∧
    (Four (M (ball c i)).commutant x y u v Ω →
      ‖x‖^2 * other (M (ball c b)) (ray Ω x) Ω r.1 + ‖y‖^2 * other (M (ball c b)) (ray Ω y) Ω r.2.1 =
      ‖u‖^2 * other (M (ball c b)) (ray Ω u) Ω r.2.2.1 + ‖v‖^2 * other (M (ball c b)) (ray Ω v) Ω r.2.2.2)

variable [TopologicalSpace.SeparableSpace H]

local notation "P" => placed (planeNet G.net) s

theorem four_samples (hx : Vector G (ray G.vacuum x) κ s) (hy : Vector G (ray G.vacuum y) κ s)
    (hu : Vector G (ray G.vacuum u) κ s) (hv : Vector G (ray G.vacuum v) κ s) (w : Display P (ray G.vacuum x) G.vacuum κ c b a i o) :
    ∃ r, Common P x y u v G.vacuum κ c b a r := by
  obtain ⟨g,hg⟩ := fit hy w.mesh
  obtain ⟨l,hl⟩ := fit hu w.mesh
  obtain ⟨r,hr⟩ := fit hv w.mesh
  have m := rings hx.state w
  have h₁ := probe w.toPair w.mesh w.disk
  have h₂ := probe w.toPair hg w.disk
  have h₃ := probe w.toPair hl w.disk
  have h₄ := probe w.toPair hr w.disk
  refine ⟨(_,_,_,_),w.mesh.sample w.disk,hg.sample w.disk,hl.sample w.disk,hr.sample w.disk,i,o,w.toPair,?_,?_⟩
  · intro h
    have hh := m.inside h₁ h₂ h₃ h₄
    rw [w.hull.algebra_eq w.mesh.chart] at hh
    exact hh h
  intro h
  have hh := m.outside h₁ h₂ h₃ h₄
  rw [w.core.algebra_eq w.mesh.chart,w.disk.algebra_eq w.mesh.chart] at hh
  exact hh h

theorem common (q : Lower.Source G τ V) (hd : Dilates G) (hΩ : ‖G.vacuum‖ = 1)
    (hx : Vector G (ray G.vacuum x) κ s) (hy : Vector G (ray G.vacuum y) κ s) (hu : Vector G (ray G.vacuum u) κ s) (hv : Vector G (ray G.vacuum v) κ s)
    (ht : Target P κ c b) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ r, Common P x y u v G.vacuum κ c b a r := by
  filter_upwards [ht.pairs q hd hx.state.scale] with a ha
  obtain ⟨i,o,g⟩ := ha
  obtain ⟨w,_⟩ := Belt.display (L := fun _ : Unit => ball c b)
    hx.state hΩ hx.unit hx.finite g (fun _ =>
      ⟨isOpen_ball,(ball_subset_ball g.cuts.upper.le).trans g.room,
        Transverse.Circles.ball _ ht.positive⟩)
  exact four_samples hx hy hu hv w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
