module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Soft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Outer
public import UniqueCFT.Entropy.Contact.Regular

/-! Lower recovery and the strict upper comparison on one refinement. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set MeasureTheory Metric Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} {ω : ℕ → Circle × ℂ}

/-- Interior strong tests on the physical refinement can use the moving
lattice circle and keep the disk and the arm in the same partner. -/
@[expose] def RecoveryOn (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (U : Ultrafilter ℕ) (V : Filter Light.Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {s : ℝ} {x : ℕ → ℝ}, Tendsto x U (𝓝 s) →
    ∀ {L R : Set ℂ}, IsOpen L → Window L → IsOpen R → Window R →
      Disjoint (closure R) (closedBall 0 (exp s) ∪ closure L) →
      Light.Strong V ((test t ω R).joint (joint t x ω L)) Ω
        (M R) (join (M (ball 0 (exp s))) (M L))

private theorem enlarge_disk_probe {r : ℝ} {R : Set ℂ} (hR : DiskProbe r R) :
    ∃ q : ℝ, r < q ∧ ∃ T : Set ℂ, closure R ⊆ T ∧ DiskProbe q T := by
  have he := (show ∀ᶠ q in 𝓝[>] r, r < q from self_mem_nhdsWithin).and
    (hR.eventually.filter_mono nhdsWithin_le_nhds)
  obtain ⟨q,hq,hR'⟩ := he.exists
  obtain ⟨a,b,hi⟩ := hR'.inside
  have ho : IsOpen (openWing q a b) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  obtain ⟨d,hd,hd'⟩ := exists_inside_thickening ho (window_openWing ..).bounded hi
  refine ⟨q,hq,thickening (d/2) R,?_,hR'.pos,isOpen_thickening,a,b,hd' _ (half_lt_self hd)⟩
  rw [← thickening_closure]
  exact self_subset_thickening (half_pos hd) _

theorem RecoveryOn.diskFinite [V.NeBot] (h : RecoveryOn Ω M t U V) (hV : V ≤ Light.mesh U)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (ht : Tendsto t U atTop) : DiskFinite Ω M := by
  intro r R hR
  obtain ⟨q,hq,T,hRT,hT⟩ := enlarge_disk_probe hR
  obtain ⟨a,b,hi⟩ := hR.inside
  obtain ⟨a',b',hi'⟩ := hT.inside
  have hD : Disjoint (closure R) (closedBall 0 r) :=
    Set.disjoint_left.mpr fun _ ha hb => (hi ha).2 hb
  have hD' : Disjoint (closure T) (closedBall 0 q) :=
    Set.disjoint_left.mpr fun _ ha hb => (hi' ha).2 hb
  obtain ⟨s,hs⟩ : ∃ s : ℝ, exp s = r := ⟨log r,exp_log hR.pos⟩
  obtain ⟨w,hw⟩ := ae_mem_cell.exists
  let ω : ℕ → Circle × ℂ := fun _ => w
  have hω : ∀ i, (ω i).2 ∈ cell := fun _ => hw
  have h₀ := h ω hω (tendsto_const_nhds (x := s)) (L := ∅) isOpen_empty
    ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩ hR.open_set hR.window
    (by simpa only [hs,closure_empty,union_empty] using hD)
  have hEq : joint t (fun _ => s) ω ∅ = center t (fun _ => s) ω := by
    funext i n
    simp [joint,center,magnify]
  rw [hEq,hs] at h₀
  obtain ⟨p,C,hp,_,hf⟩ := soft_sampled (ω := ω) ht (tendsto_const_nhds (x := s)) hω
    hR.window hT.open_set hT.window (hs.symm ▸ hq) hRT hD'
  have hfin := finite_of_soft hΩ (h₀.mono le_rfl (le_join_left _ _)) hp (hf.filter_mono hV)
  exact hfin.swap hΩ (hm.locality (hD.mono subset_closure ball_subset_closedBall))

/-- The strict outer bound uses the given physical upper tests, the actual
binary tail and the finite integral from interior recovery. -/
theorem outer_on (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hfin : DiskFinite Ω M) (ht : Tendsto t U atTop) {s r : ℝ} (hx : Tendsto x U (𝓝 s))
    (hω : ∀ i, (ω i).2 ∈ cell) {R T : Set ℂ} (hR : Window R)
    (hT : DiskProbe r T) (hr : exp s < r) (hRT : closure R ⊆ T)
    (hTest : Test V (Light.Patch.joint (test t ω R) (center t x ω))
      (resolvent Ω (M T) (M (ball 0 r))))
    {y : ℝ} (hy : diskReading Ω M r T < y) :
    ∀ᶠ j in V, Light.Patch.cost (test t ω R) (center t x ω) j < y := by
  obtain ⟨a,b,hi⟩ := hT.inside
  have hd : Disjoint (closure T) (closedBall 0 r) :=
    Set.disjoint_left.mpr fun _ ha hb => (hi ha).2 hb
  obtain ⟨p,C,hp,hC,hs⟩ := soft_sampled ht hx hω hR hT.open_set hT.window hr hRT hd
  have ha := hm.locality (hd.mono subset_closure ball_subset_closedBall)
  exact eventually_lt hΩ (Light.Patch.positive _ _) (Light.Patch.normalized _ _)
    hp hC (hs.filter_mono hV) hTest ((hfin hT).swap hΩ ha.symm)
    ((mutual_swap hΩ ha).trans_lt hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
