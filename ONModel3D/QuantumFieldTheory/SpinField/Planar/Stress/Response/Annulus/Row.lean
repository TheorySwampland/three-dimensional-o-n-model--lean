module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Frame

/-! A single row of the full finite table needs at most six annulus estimates, counted before integrating the public heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



namespace Frame

variable {s : Frame} {m G : ℝ}

def activeTV (s : Frame) (j : s.Label) (η : Height.Label) (E : ℝ) : Prop :=
  (s.view η).pos j ∈ Support.active s.u → ∀ δ, Nets.shellScale δ →
    Height.Endpoint.tv s.ν (s.view η).signal
      (Support.inner (mesh s.n) ((s.view η).pos j) (δ * (s.h*s.M)))
      (Support.exterior (s.view η) (mesh s.n) s.h ((s.view η).pos j) (δ * (s.h*s.M))) ≤ E

def ordinaryTV (s : Frame) (j : s.Label) (η : Height.Label) (E : ℝ) : Prop :=
  ∀ i : Grid.Net.Index s.N.k s.L, j = .inl i →
    let r := s.N.anchor (s.refresh η) (s.b,i.val)
    r ∈ s.R.roots (mesh s.n) →
    let V := Root.localTable s.ν s.W (Grid.heights s.N.k s.N.D) s.N.k s.n s.h s.M r
      (s.N.cellRecord s.b r (s.refresh η,i.val))
    Price.localTV (s.view η) V s.ν (mesh s.n) s.h (s.h*s.M) ≤ E

def markTV (s : Frame) (j : s.Label) (η : Height.Label) (m G E : ℝ) : Prop :=
  (s.view η).pos j ∈ Support.active s.u →
    ∃ (I : Type) (_ : Fintype I) (V : Grid.Table I) (e : I ↪ s.Label),
      Mesh.Root.Trim {s.view η with root := j} V e (100 * (s.h*s.M)) ∧
      Price.localTV (s.view η) V s.ν (mesh s.n) s.h (s.h*s.M) ≤ E ∧
      Price.centerTV s.ν V (mesh s.n) s.h (s.h*s.M) E ∧
      Probe.Weighted s.ν (s.view η) V e m G

/-- The rigid derivative estimate itself is independent of the shell argument. -/
def Rigid (s : Frame) (m G : ℝ) : Prop :=
  ∀ j : s.Label, ‖s.table.pos j‖ ≤ s.d →
    ∃ (I : Type) (_ : Fintype I) (V : Height.Label → Grid.Table I) (e : I ↪ s.Label),
      s.Crop j e V ∧ ∀ η, Probe.Weighted s.ν (s.view η) (V η) e m G

theorem Valid.full (hs : s.Valid) (j : s.Label) :
    ∃ f, Budget f (2*s.E) ∧ ∀ η, s.activeTV j η (f η) := by
  by_cases hj : s.table.pos j ∈ Support.active s.u
  · let V (η : Height.Label) := {s.view η with root := j}
    have ht : s.Crop j (Function.Embedding.refl _) V :=
      fun _ => ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun i _ => ⟨i,rfl⟩⟩
    obtain ⟨f,hf,he⟩ := hs.centerTV ((hs.active _ hj).trans (by linarith)) ht
    exact ⟨f,hf,fun η _ => he η⟩
  exact ⟨_, Budget.zero (mul_nonneg zero_le_two hs.nonneg),
    fun η ha => (hj (by rwa [s.pos] at ha)).elim⟩

theorem Valid.ordinary (hs : s.Valid) (j : s.Label) :
    ∃ f, Budget f s.E ∧ ∀ η, s.ordinaryTV j η (f η) := by
  rcases j with j|j
  · let r := s.N.anchor s.w (s.b,j.val)
    by_cases hr : r ∈ s.R.roots (mesh s.n)
    · have hj : j.val ∈ s.N.single s.w r s.b := (s.N.wide_frame s.w.1 s.b).mem_labels.mpr rfl
      have he := Root.covers s.R hs.phase hs.length hs.ready.positive hs.ready.spacing
        hs.ready.depth hs.ready.width hs.positive hs.carrier
      have e : Root.Contains s.N.k s.M s.L j.val := he r hr j.val hj
      let V (η : Height.Label) := Root.localTable s.ν s.W (Grid.heights s.N.k s.N.D)
        s.N.k s.n s.h s.M r (s.N.cellRecord s.b r (s.refresh η,j.val))
      have ht : s.Crop (.inl j) e.labels V := by
        intro η
        have hi : j.val ∈ s.N.single (s.refresh η) r s.b :=
          (s.N.wide_frame _ s.b).mem_labels.mpr (s.anchor η j.val)
        exact hs.ready.trim s.ν s.z s.W hs.length hr hi e s.c hs.left hs.right
      refine ⟨_, hs.localTV (hs.anchor_bound j hr) ht, ?_⟩
      intro η i hi
      obtain rfl := Sum.inl.inj hi
      rw [s.anchor]
      exact fun _ => le_rfl
    refine ⟨_, Budget.zero hs.nonneg, ?_⟩
    intro η i hi
    obtain rfl := Sum.inl.inj hi
    rw [s.anchor]
    exact fun h => (hr h).elim
  · exact ⟨_, Budget.zero hs.nonneg, fun _ _ h => (Sum.inr_ne_inl h).elim⟩

theorem Valid.mark (hs : s.Valid) (hr : s.Rigid m G) (j : s.Label) :
    ∃ f, Budget f (3*s.E) ∧ ∀ η, s.markTV j η m G (f η) := by
  by_cases hj : s.table.pos j ∈ Support.active s.u
  · obtain ⟨I,hI,V,e,ht,hw⟩ := hr j (hs.active _ hj)
    have hp : ‖s.table.pos j‖ ≤ s.d+2 := by linarith [hs.active _ hj]
    obtain ⟨f,hf,he⟩ := hs.centerTV hp ht
    have hg := hs.localTV hp ht
    refine ⟨_, (hg.add hf).mono (by linarith), ?_⟩
    intro η _
    exact ⟨I,hI,V η,e,ht η,le_add_of_nonneg_right (hf.nonneg η),
      fun δ hδ => (he η δ hδ).trans (le_add_of_nonneg_left (hg.nonneg η)),hw η⟩
  exact ⟨_, Budget.zero (mul_nonneg (by norm_num) hs.nonneg),
    fun η ha => (hj (by rwa [s.pos] at ha)).elim⟩

theorem Valid.row (hs : s.Valid) (hr : s.Rigid m G) (j : s.Label) :
    ∃ f, Budget f (6*s.E) ∧ ∀ η, s.activeTV j η (f η) ∧
      s.ordinaryTV j η (f η) ∧ s.markTV j η m G (f η) := by
  obtain ⟨f,hf,h₁⟩ := hs.full j
  obtain ⟨g,hg,h₂⟩ := hs.ordinary j
  obtain ⟨r,hr,h₃⟩ := hs.mark hr j
  refine ⟨_, ((hf.add hg).add hr).mono (by linarith), ?_⟩
  intro η
  have hl : f η ≤ f η+g η+r η := by linarith [hg.nonneg η, hr.nonneg η]
  have hm : g η ≤ f η+g η+r η := by linarith [hf.nonneg η, hr.nonneg η]
  have hn : r η ≤ f η+g η+r η := le_add_of_nonneg_left ((hf.add hg).nonneg η)
  refine ⟨fun ha δ hδ => (h₁ η ha δ hδ).trans hl,
    fun i hi ha => (h₂ η i hi ha).trans hm, fun ha => ?_⟩
  obtain ⟨I,hI,V,e,ht,h₄,h₅,h₆⟩ := h₃ η ha
  exact ⟨I,hI,V,e,ht,h₄.trans hn,fun δ hδ => (h₅ δ hδ).trans hn,h₆⟩

theorem Valid.panel (hs : s.Valid) (hr : s.Rigid m G) :
    ∃ F, Budget F (6 * (Price.count s.N.k s.d * s.h⁻¹ ^ 3) * s.E) ∧
      ∀ η, Price.Endpoints s.N s.b (s.refresh η) s.R s.ν s.z s.W s.A s.h s.n
        s.x s.y s.L s.c (F η) ∧
        Price.Fitted (s.view η) s.ν (mesh s.n) s.u s.h (s.h*s.M) m (F η) G := by
  choose f hf hrow using hs.row hr
  have hd := Price.dimension s.N.hk hs.ready.spacing hs.small hs.positive
  have hc : (Fintype.card s.Label : ℝ) ≤ Price.count s.N.k s.d * s.h⁻¹ ^ 3 :=
    (Price.card_le_dimension _).trans hd
  have he : (Fintype.card s.Label : ℝ) * (6*s.E) ≤
      6 * (Price.count s.N.k s.d * s.h⁻¹ ^ 3) * s.E := by
    rw [← mul_assoc, mul_comm _ 6]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hs.nonneg
  refine ⟨_, (Budget.sum hf).mono he, fun η => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j hj δ hδ
    exact ((hrow j η).1 hj δ hδ).trans (Budget.term hf η j)
  · intro j
    exact fun h => ((hrow (.inl j) η).2.1 j rfl h).trans (Budget.term hf η _)
  · intro j hj
    obtain ⟨I,hI,V,e,ht,h₁,h₂,h₃⟩ := (hrow j η).2.2 hj
    exact ⟨I,hI,V,e,ht,h₁.trans (Budget.term hf η j),
      fun δ hδ => (h₂ δ hδ).trans (Budget.term hf η j),h₃⟩

end Frame


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
