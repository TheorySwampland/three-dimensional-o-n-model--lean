module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.ProbeRefinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Refined

/-! Transfer of the full arm charge on a single physical refinement. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set MeasureTheory Metric Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Net)
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {V : Filter Light.Index} {s u v : ℝ} {e : ℝ → ℝ}

/-- Bounded outer tests use strictly enlarged separated windows. -/
@[expose] def UpperOn (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (U : Ultrafilter ℕ) (V : Filter Light.Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {s : ℝ} {x : ℕ → ℝ}, Tendsto x U (𝓝 s) →
    ∀ {R T : Set ℂ} {r : ℝ}, Window R → DiskProbe r T → exp s < r → closure R ⊆ T →
      Test V ((test t ω R).joint (center t x ω)) (resolvent Ω (M T) (M (ball 0 r)))

private theorem charge_inner [V.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hrec : RecoveryOn Ω M t U V) (hup : UpperOn Ω M t U V)
    (hf : DiskFinite Ω M) (hs : RegularRadius Ω M (exp s))
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (Plane.entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) {L R : Set ℂ}
    (hp : ArmProbe (exp s) (u*exp s) (v*exp s) L R) (hL : IsOpen L) :
    chargeAt Ω (M (ball 0 (exp s))) (join (M (ball 0 (exp s))) (M L)) (M R) ≤
      ENNReal.ofReal (e u + e v - e (u+v)) := by
  obtain ⟨ω,hω,hplace⟩ := place hν hU hx he hu hv
  have hA : IsOpen (rightArm (exp s) (v*exp s)) := by
    rw [← rightAt_zero]
    exact isOpen_rightAt _ _ _
  obtain ⟨p,hp₁,hp₂⟩ := index hA hp.right.bounded.isCompact_closure hp.right_inside
  obtain ⟨T,hT,hTp,hTi,hreg⟩ := hs.exists_probe hΩ hm.isotone hf (exp_pos _) hp₂
  have hR' := subset_closure.trans (hp₁.trans hTp)
  have hDT : DiskProbe (exp s) T := ⟨exp_pos _,hT,0,v*exp s,hTi⟩
  have hprobe : ArmProbe (exp s) (u*exp s) (v*exp s) L T :=
    ⟨hp.left,hDT.window,hp.left_inside,hTi⟩
  have htd : Disjoint (closure T) (closedBall 0 (exp s)) :=
    Set.disjoint_left.mpr fun _ hz hh => (hTi hz).2 hh
  have hlt : Disjoint (closure L) (closure T) :=
    (left_right_disjoint _ (mul_pos hu (exp_pos _)).le (mul_pos hv (exp_pos _)).le).mono hp.left_inside hTi
  have hld : Disjoint (ball 0 (exp s)) L := Set.disjoint_left.mpr fun _ hz hy =>
    (hp.left_inside (subset_closure hy)).2 (ball_subset_closedBall hz)
  have hta := hm.locality (htd.mono subset_closure ball_subset_closedBall)
  have hstrong := hrec ω hω hx hL hp.left hT hDT.window
    (disjoint_union_right.mpr ⟨htd,hlt.symm⟩)
  refine (chargeAt_mono Ω _ _ (hm.isotone hR')).trans ?_
  refine charge_of_refinement hV hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix _ hT hDT.window.bounded) (hm.matrix _ hL hp.left.bounded) (hm.locality hld)
    (hta.symm.join_left (hm.locality (hlt.mono subset_closure subset_closure)))
    (fit t ω hx hu hv hprobe) hstrong ((hf hDT).swap hΩ hta.symm) ?_ (hplace hprobe)
  intro y hy
  rw [mutual_swap hΩ hta] at hy
  obtain ⟨r,Q,hr,hTQ,hQ,hy'⟩ := hreg y hy
  exact outer_on hV hΩ hm hf ht hx hω hDT.window hQ hr hTQ
    (hup ω hω hx hDT.window hQ hr hTQ) hy'

/-- The extended-real contact bound at every good radius and for all
moves on the same scale ultrafilter. -/
theorem bounded_contact [V.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    (hrec : RecoveryOn Ω (planeNet N) t U V) (hup : UpperOn Ω (planeNet N) t U V) :
    ∀ᵐ s : ℝ, ∀ (x : ℕ → ℝ), Tendsto x U (𝓝 s) →
      ∀ (e : ℝ → ℝ), ArmLimit (Plane.entropy ν) t U x e →
      ∀ u v : ℝ, 0 < u → 0 < v →
        cutContact Ω (planeNet N) (exp s) 0 (u*exp s) (v*exp s) ≤
          ENNReal.ofReal (e u + e v - e (u+v)) := by
  let M := planeNet N
  have hf := hrec.diskFinite hV hΩ hm ht
  have hc := hf.countable_exception hΩ hm.isotone
  filter_upwards [ae_iff.mpr ((hc.preimage exp_injective).measure_zero volume)] with s hs
  intro x hx e he u v hu hv
  let A := leftArm (exp s) (u*exp s)
  let B := rightArm (exp s) (v*exp s)
  let D := ball (0:ℂ) (exp s)
  have ha : IsOpen A := by unfold A; rw [← leftAt_zero]; exact isOpen_leftAt _ _ _
  have hb : IsOpen B := by unfold B; rw [← rightAt_zero]; exact isOpen_rightAt _ _ _
  obtain ⟨L,hl,hl',hi⟩ := exhausts N Ω A ha (M D)
  obtain ⟨R,hr,hr',hj⟩ := exhausts N Ω B hb (M D)
  have ha' : Bornology.IsBounded A := (window_openWing ..).bounded
  have hb' : Bornology.IsBounded B := (window_openWing ..).bounded
  have hL (i) : L i ⊆ A := subset_closure.trans (hl' i)
  have hR (i) : R i ⊆ B := subset_closure.trans (hr' i)
  have hda : Disjoint D A := Set.disjoint_left.mpr fun _ hd ha => ha.2 (ball_subset_closedBall hd)
  have hdb : Disjoint D B := Set.disjoint_left.mpr fun _ hd hb => hb.2 (ball_subset_closedBall hd)
  have hab : Disjoint A B := left_right_disjoint _ (mul_pos hu (exp_pos _)).le
    (mul_pos hv (exp_pos _)).le
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  apply charge_le_of_exhaustion hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix B hb hb') (fun i => hm.matrix _ (hl i) (ha'.subset (hL i)))
    (fun i => hm.matrix _ (hr i) (hb'.subset (hR i))) (fun i => hm.isotone (hL i))
    (fun i => hm.isotone (hR i)) hi hj (hm.locality hda)
    ((hm.locality hdb).join_left (hm.locality hab))
  intro i j
  exact charge_inner hν hU hV ht hΩ hm hrec hup hf hs hx he hu hv
    ⟨⟨(hl i).measurableSet,ha'.subset (hL i)⟩,
      ⟨(hr j).measurableSet,hb'.subset (hR j)⟩,hl' i,hr' j⟩ (hl i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
