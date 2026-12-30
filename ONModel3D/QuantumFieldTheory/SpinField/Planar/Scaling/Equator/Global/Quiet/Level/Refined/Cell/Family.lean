module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Scale

/-! Nested families inside the normalized hull. A single countable
exception for such a family works at all positive scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter
open Physical (thickness hull core Nested)

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

open UniqueCFT.Entropy.Sweep (PlanarMap magnify)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv)
open scoped Pointwise

variable {Ω : H}

variable {D E' : ℝ → Set ℂ}

structure Family (D : ℝ → Set ℂ) : Prop where
  nested : Nested D
  inside : ∀ κ ∈ Ioo (1:ℝ) 2, D κ ⊆ hull κ
  rim : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}, Seamless M →
      ∀ κ ∈ Ioo (1:ℝ) 2, Seam M (frontier (D κ))

theorem Family.arc (a b : ℝ) : Family (Physical.arc a b) :=
  ⟨Physical.arc_nested a b,fun _ _ => (arc_inside ..).trans sdiff_subset,
    fun w _ hκ => rim_arc w hκ a b⟩

theorem Family.frame (t a b : ℝ) :
    Family (fun κ => rotation (Circle.exp t) ⁻¹' Physical.arc a b κ) := by
  simp only [preimage_arc]
  exact Family.arc _ _

theorem Family.union (d : Family D) (e : Family E') :
    Family (fun κ => D κ ∪ E' κ) :=
  ⟨d.nested.union e.nested,fun κ hκ => union_subset (d.inside κ hκ) (e.inside κ hκ),
    fun w κ hκ => rim_union w (d.rim w κ hκ) (e.rim w κ hκ)⟩

theorem Family.inter (d : Family D) (e : Family E') :
    Family (fun κ => D κ ∩ E' κ) :=
  ⟨d.nested.inter e.nested,fun κ hκ => inter_subset_left.trans (d.inside κ hκ),
    fun w κ hκ => rim_inter w (d.rim w κ hκ) (e.rim w κ hκ)⟩

theorem Family.disk : Family hull where
  nested := ⟨fun _ => isOpen_ball,fun _ => ⟨measurableSet_ball,isBounded_ball⟩,
    fun hs hκ => Physical.hull_strict hs hκ⟩
  inside _ _ := Subset.rfl
  rim w _ hκ := Cell.disk w 0 (Physical.hull_pos hκ)

def shell (κ : ℝ) := hull κ \ closure (core κ)

theorem shell_open (κ : ℝ) : IsOpen (shell κ) := isOpen_ball.sdiff isClosed_closure

theorem shell_nonempty (hκ : κ ∈ Ioo (1:ℝ) 2) : (shell κ).Nonempty := by
  have hp := (Physical.gap_one hκ).pos
  refine ⟨1,mem_ball_zero_iff.mpr ?_,fun h => ?_⟩
  · rw [norm_one]
    exact lt_add_of_pos_right _ hp
  have he := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall h)
  rw [norm_one] at he
  exact (sub_lt_self _ hp).not_ge he

theorem shell_strict (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (h : s < κ) :
    closure (shell κ) ⊆ shell s := by
  have hl : closure (shell κ) ⊆ (core κ)ᶜ :=
    closure_minimal (fun _ hz hi => hz.2 (subset_closure hi)) isOpen_ball.isClosed_compl
  intro z hz
  exact ⟨Physical.hull_strict hs hκ h (closure_mono sdiff_subset hz),
    fun he => hl hz (Physical.core_strict hs hκ h he)⟩

theorem Family.shell : Family Cell.shell where
  nested := ⟨fun _ => shell_open _,fun _ => ⟨(shell_open _).measurableSet,
    isBounded_ball.subset sdiff_subset⟩,fun hs hκ => shell_strict hs hκ⟩
  inside _ _ := sdiff_subset
  rim w _ hκ := rim_outside w (Cell.disk w 0 (Physical.hull_pos hκ))
    (Cell.disk w 0 (Physical.core_pos hκ))

def Dilates (G : Ground H) : Prop := ∀ t : ℝ, 0 < t →
  PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => t • z)

variable [TopologicalSpace.SeparableSpace H]

theorem Family.exception (d : Family D) (q : Lower.Source G τ V) (hm : Dilates G) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ ∀ s : ℝ, 0 < s →
      InteriorExact (placed (planeNet G.net) s) (envelope κ) (D κ)}.Countable := by
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  refine (countable_inside q d.nested d.inside (d.rim w)).mono ?_
  rintro κ ⟨hκ,he⟩
  exact ⟨hκ,fun h => he fun s hs => (interior_scaled hs (hm s hs) isOpen_ball isBounded_ball
    (d.nested.opened hκ) (d.nested.window hκ).bounded).mpr h⟩

theorem Family.outer_exception (d : Family D) (q : Lower.Source G τ V) (hm : Dilates G)
    (hn : ∀ κ ∈ Ioo (1:ℝ) 2, (D κ).Nonempty) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ ∀ s : ℝ, 0 < s →
      ExteriorExact (placed (planeNet G.net) s) (envelope κ) (D κ)}.Countable := by
  refine (countable_outside q d.nested d.inside hn).mono ?_
  rintro κ ⟨hκ,he⟩
  exact ⟨hκ,fun h => he fun s hs => (exterior_scaled hs (hm s hs) isOpen_ball isBounded_ball
    (d.nested.opened hκ) (d.nested.window hκ).bounded).mpr h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
