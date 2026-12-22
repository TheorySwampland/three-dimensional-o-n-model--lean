module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mirror

/-! The finite folded comparison passes to a free state on a symmetric
exhaustion. Keep the two optional unit charges so that one can average
the mixed insertion over an arbitrary symmetric magnetic window.
See switch/visit/macro.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Bridge.Position (insertion insertion_apply value)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
  {k m : ℕ} {u v : Site}

def pairReading (ν : ProbabilityMeasure (SpinConfiguration 2)) (k m : ℕ)
    (u v : Site) (i j : Option Site) : ℝ :=
  ∫ σ, XY.re (insertion k m u v i j (fun w => XY.point (σ w))) ∂ν.toMeasure

/-- All four choices of the optional endpoints, counted with multiplicity. -/
def mirrorSum (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Site → Site)
    (k m : ℕ) (u v : Site) (i j : Option Site) : ℝ :=
  pairReading ν k m u v i j + pairReading ν k m u v (i.map T) j +
    (pairReading ν k m u v i (j.map T) + pairReading ν k m u v (i.map T) (j.map T))

theorem continuous_pairReading (k m : ℕ) (u v : Site) (i j : Option Site) :
    Continuous fun ν => pairReading ν k m u v i j := by
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      XY.re (insertion k m u v i j (fun w => XY.point (σ w))) :=
    XY.continuous_re.comp ((map_continuous (insertion k m u v i j)).comp
      (continuous_pi fun w => XY.point.continuous.comp (continuous_apply w)))
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(SpinConfiguration 2,ℝ))

theorem continuous_mirrorSum (T : Site → Site) (k m : ℕ) (u v : Site) (i j : Option Site) :
    Continuous fun ν => mirrorSum ν T k m u v i j := by
  have hc := continuous_pairReading k m u v
  exact ((hc i j).add (hc _ j)).add ((hc i _).add (hc _ _))

theorem free_pairReading (hβ : 0 ≤ β) (k m : ℕ) (u v : ↥Λ) (i j : Option ↥Λ) :
    XY.fourier (Bridge.freeGraph hβ Λ).charge (Bridge.freeGraph hβ Λ).coupling
      (insertion k m u v i j) =
    pairReading (XY.freeLaw β Λ) k m u.val v.val (i.map Subtype.val) (j.map Subtype.val) := by
  rw [Bridge.freeGraph_fourier,← XY.readings_charge_one,readings,pairReading]
  apply integral_congr_ae
  filter_upwards with σ
  change XY.re (insertion k m u v i j (fun w => XY.point (σ w.val)) * 1) = _
  rw [mul_one,insertion_apply,insertion_apply]
  cases i <;> cases j <;> rfl

variable (F : Bridge.Position.Fold Site)

theorem free_mirrorSum (hβ : 0 ≤ β) (h : ∀ x ∈ Λ, F.mirror x ∈ Λ)
    (k m : ℕ) (u v : ↥Λ) (i j : Option ↥Λ) :
    XY.angleAverage (Bridge.freeGraph hβ Λ).charge (Bridge.freeGraph hβ Λ).coupling 1
        (Bridge.Position.panel (F.restrict h).mirror k m u v i j) =
      mirrorSum (XY.freeLaw β Λ) F.mirror k m u.val v.val (i.map Subtype.val) (j.map Subtype.val) := by
  rw [(F.restrict h).fourier_panel]
  simp only [free_pairReading,mirrorSum,Option.map_map]
  rfl

private theorem eventually_inside (i : Option Site) :
    ∀ᶠ r in atTop, ∃ t : Option ↥(F.region r), t.map Subtype.val = i := by
  cases i with
  | none => exact Eventually.of_forall fun _ => ⟨none,rfl⟩
  | some i =>
    filter_upwards [F.covers {i}] with r h
    exact ⟨some ⟨i,h (Finset.mem_singleton_self _)⟩,rfl⟩

theorem mirrorSum_le_of_nonpos (hL : F.Lattice) (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hk : k = 1 ∨ k = 2) (hm : m = 1 ∨ m = 2)
    (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) (i j : Option Site) :
    mirrorSum ν F.mirror k m u (F.mirror v) i j ≤ mirrorSum ν F.mirror k m u v i j := by
  rw [free_unique hν (XY.freeState_free hβ)]
  have ht := XY.tendsto_freeLaw hβ F.covers
  have hc := fun y => continuous_mirrorSum F.mirror k m u y i j
  refine le_of_tendsto_of_tendsto (((hc (F.mirror v)).tendsto _).comp ht)
    (((hc v).tendsto _).comp ht) ?_
  filter_upwards [F.covers {u,v},eventually_inside F i,eventually_inside F j] with r h hi hj
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  let x : ↥(F.region r) := ⟨u,h (by simp)⟩
  let y : ↥(F.region r) := ⟨v,h (by simp)⟩
  have hle := (F.restrict (F.region_closed r)).panel_le (Bridge.freeGraph hβ _)
    (F.compatible (F.region_closed r) hL hβ) hk hm (u := x) (v := y) hu hv a b
  rw [free_mirrorSum,free_mirrorSum,ha,hb] at hle
  exact hle

def reverseFold : Bridge.Position.Fold Site where
  mirror := F.mirror
  level x := -F.level x
  involutive := F.involutive
  flip x := by rw [F.flip]
  fixed x h := F.fixed x (neg_eq_zero.mp h)

theorem lattice_reverse (hL : F.Lattice) : (reverseFold F).Lattice where
  step := hL.step
  cross x i := by
    refine (hL.cross x i).imp ?_ id
    simp only [Bridge.Position.Fold.commonSide,reverseFold]
    omega

theorem mirrorSum_le (hL : F.Lattice) (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hk : k = 1 ∨ k = 2) (hm : m = 1 ∨ m = 2)
    (hs : F.commonSide u v) (i j : Option Site) :
    mirrorSum ν F.mirror k m u (F.mirror v) i j ≤ mirrorSum ν F.mirror k m u v i j := by
  rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact mirrorSum_le_of_nonpos F hL hβ hν hk hm hu hv i j
  · exact mirrorSum_le_of_nonpos (reverseFold F) (lattice_reverse F hL) hβ hν hk hm
      (u := u) (v := v) (neg_nonpos.mpr hu) (neg_nonpos.mpr hv) i j

theorem pairReading_le (hL : F.Lattice) (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hk : k = 1 ∨ k = 2) (hm : m = 1 ∨ m = 2) (hs : F.commonSide u v) :
    pairReading ν k m u (F.mirror v) none none ≤ pairReading ν k m u v none none := by
  have h := mirrorSum_le F hL hβ hν hk hm hs none none
  simp only [mirrorSum,Option.map_none] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
