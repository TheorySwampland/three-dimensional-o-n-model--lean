module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.LocalizedRecovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Fixed separated window realizations from the exterior commutant test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Light (Patch Index)
open Light.Ultra Light.Recover
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ω : ℕ → Circle × ℂ}

/-- Relative distance to the complement of a fixed window on the lattice. -/
theorem fixed_margin {A B : Set ℂ} (hB : IsOpen B) (hwB : Window B) (hAB : closure A ⊆ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U, ∀ n, ∀ a ∈ test t ω A i n, ∀ b,
      ‖position (ω i) b - position (ω i) a‖ ≤ exp (t i)*δ → b ∈ test t ω B i n := by
  obtain ⟨δ,hδ,h⟩ := inner_margin (t := t) (ω := ω) (U := U) (s := 0) (x := fun _ => 0)
    tendsto_const_nhds
    hB hB hwB hwB (D := ∅) (by simp) hAB hAB
  exact ⟨δ,hδ,h.mono fun _ hi n => (hi n).1⟩

private theorem pair_fit {A B : Set ℂ} (hV : (V : Filter Index) ≤ Light.mesh U)
    (hwA : Window A) (hwB : Window B) (hd : Disjoint A B) :
    ∀ᶠ p : Index in V, Disjoint (test t ω A p.1 p.2.1) (test t ω B p.1 p.2.1) ∧
      test t ω A p.1 p.2.1 ∪ test t ω B p.1 p.2.1 ⊆ Plane.layer p.2.1 := by
  refine (Light.eventually_mesh.mpr (.of_forall fun i => ?_)).filter_mono hV
  have hN : 0 < exp (t i) := exp_pos _
  have hD : Disjoint (magnify (exp (t i)) A) (magnify (exp (t i)) B) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    have he' : b = a := (smul_right_injective ℂ hN.ne') he
    exact Set.disjoint_left.mp hd ha (he' ▸ hb)
  filter_upwards [Plane.Limit.eventually_layer (test t ω A i 0),
    Plane.Limit.eventually_layer (test t ω B i 0)] with _ hi hj
  exact .of_forall fun _ => ⟨sites_disjoint (hwA.magnify hN) (hwB.magnify hN) hD (ω i),
    Finset.union_subset hi hj⟩

/-- A vacuum-preserving plane representation and exterior locality on
compact supports realize all pairs of positively separated windows. -/
theorem pairs_of_localized (hV : (V : Filter Index) ≤ Light.mesh U)
    (hm : PlanarLocal (planeNet N))
    (hLoc : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
      ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V Light.Wave.state ∧
      ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
        (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V, ∀ a ∈ test t ω A p.1 p.2.1, ∀ b,
          ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
        Localized V W P (planeNet N A)) : Pairs Ω (planeNet N) t V := by
  intro ω hω A B hA hwA hB hwB hd
  obtain ⟨W,hΩ,hLoc⟩ := hLoc ω hω
  let P := test t ω A
  let Q := test t ω B
  have hGap : Disjoint A B := hd.mono subset_closure subset_closure
  have hFit := pair_fit (t := t) (ω := ω) hV hwA hwB hGap
  have hstrong : Light.Strong V (P.joint Q) Ω (planeNet N A) (join (planeNet N ∅) (planeNet N B)) := by
    apply strong_interior hm isOpen_empty hB hA (by simpa only [empty_union] using hGap)
    intro D C E _ hC hE hD hCB hEA
    have hwC : Window C := ⟨hC.measurableSet,hwB.bounded.subset (subset_closure.trans hCB)⟩
    have hwE : Window E := ⟨hE.measurableSet,hwA.bounded.subset (subset_closure.trans hEA)⟩
    obtain ⟨δ,hδ,hP⟩ := fixed_margin (t := t) (ω := ω) (U := U) hA hwA hEA
    obtain ⟨ε,hε,hQ⟩ := fixed_margin (t := t) (ω := ω) (U := U) hB hwB hCB
    have hwest := hLoc hE hwE P ⟨δ,hδ,
      (Light.eventually_mesh.mpr (hP.mono fun _ hi => .of_forall fun n => .of_forall fun _ => hi n)).filter_mono hV⟩
    have heast : Localized V W (P.remove Q) (planeNet N C) := by
      refine hLoc hC hwC (P.remove Q) ⟨ε,hε,?_⟩
      have hQ' : ∀ᶠ p : Index in V, ∀ a ∈ test t ω C p.1 p.2.1, ∀ b,
          ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*ε → b ∈ Q p.1 p.2.1 :=
        (Light.eventually_mesh.mpr (hQ.mono fun _ hi => .of_forall fun n => .of_forall fun _ => hi n)).filter_mono hV
      filter_upwards [hQ',hFit] with p hp hh a ha b hb
      have hq := hp a ha b hb
      exact Finset.mem_sdiff.mpr ⟨hq,fun hp => Finset.disjoint_left.mp hh.1 hp hq⟩
    exact (Light.Recover.strong_mesh (hFit.mono fun _ h => h.2) hV hΩ hwest heast).mono le_rfl
      (PulseWord.Algebra.join_le.mpr ⟨planeNet_monotone N
        (subset_closure.trans (hD.trans (empty_subset _))),le_rfl⟩)
  exact hstrong.mono le_rfl (le_join_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
