module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Asymmetric

/-! Joint angular tests at a fixed positive distance from the
plane. The tested scale may be much smaller than the outer face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Valid normalizedLaw)
open Stiffness.Markov (mirror reindex)
open Boundary (centered)
open Forward.Region (zone normal)
open Collar (table)
open Recovery (location)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s a c δ : ℝ}
    {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {j : ι → ℕ}
    {X Y Z : ι → Reading} {M : ι → Pair}

open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Mixing (borel)
open Thermal.Dose.Transport.Physical.Sample (Strong)
open Wall.Separation.Patch (WeakZero normalized_source unitSource sourceScale)
open NonGaussian (betaChi)
open Wall.Separation.Patch.Density (behind)
open Plane.Heat (joined)

variable {P : Fiber} [CompleteSpace P.E] {C : Frame P (U:Filter ι)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {r : Collar.Sample h ρ π G}
    {hν : IsFreeBoundaryState betaChi ν}

variable {v x y : ℝ}

def Tests (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t w s v : ℝ)
    (M : ι → Pair) : Prop :=
  ∀ a > (0:ℝ), ∀ X Y : ι → Reading, (∀ i, Valid (X i)) → (∀ i, Valid (Y i)) →
    (∀ᶠ i in l, DependsOn (X i) (table h (Forward.Region.zone t v a true) (j i))) →
    (∀ᶠ i in l, DependsOn (Y i) (table h (Forward.Region.zone t v a false) (j i))) →
    Margin.Passes h l j (face h t w s ∘ j) M (fun i σ => X i σ * Y i σ)

theorem Sides.tests (hr : Heat.Regular C (u ∘ j))
    (ha : Boundary.Access C (u ∘ j)) (hd : Boundary.Magnetic r hν j C)
    (hS : IsRawField S) (ht : 0 < t) (hv : 0 < v) (hs : 0 < outsideRadius w s)
    (hj : Tendsto j U atTop) (hx : 0 < x) (hy : 0 < y)
    (he : Sides U (u ∘ j) (level t u ∘ j) x y M)
    (hm : ∃ q > (0:ℝ), Tendsto (fun i => ((fieldMeasure (M i)).mass:ℝ)) U (𝓝 q)) :
    Tests h U j t w s v M := by
  obtain ⟨A,B,d,hA,hB,hp⟩ := he
  intro a ha' X Y hX hY h₁ h₂ Z hm' hb hz hZ
  let c := min (a/2) (min x y/4)
  have hc : 0 < c := by unfold c; positivity
  have hca : c < a := (min_le_left _ _).trans_lt (half_lt_self ha')
  have hcd : 2*c ≤ min x y := by
    linarith only [show c ≤ min x y/4 from min_le_right _ _,hc]
  have hi := panels h hj ht hv hc hca true hX h₁
  have hj' := panels h hj ht hv hc hca false hY h₂
  have hv' : 0 < 3*v := by positivity
  obtain ⟨_,hu⟩ := hr.point hc hv' hx (hcd.trans (min_le_left ..)) hA hi
  obtain ⟨_,hw⟩ := hr.point hc hv' hy (hcd.trans (min_le_right ..)) hB hj'
  have hl := response ha hd hS ht hs hj hm' hb hz hZ
    (hA.inward hr.grows hx hi) (hB.inward hr.grows hy hj') hu hw
  obtain ⟨q,hq,hk⟩ := hm
  have hh := (hk.inv₀ hq.ne').mul (hl.const_mul d)
  rw [mul_zero,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hp,hk.eventually_const_lt hq] with i hi hk'
  rw [centered_source hk' (level t u (j i)),← integral_const_mul]
  refine congrArg (((fieldMeasure (M i)).mass:ℝ)⁻¹ * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only [joined]
  rw [unfolded]
  dsimp only [Function.comp_apply] at hi ⊢
  rw [hi]
  simp only [folded,Bool.false_eq_true,ite_false,centered,Function.comp_apply]
  ring

open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Delete.Exterior (Motion)
open Axial (far)

variable {Γ : Type*} [AddCommGroup Γ] {V : Ultrafilter ℕ} {L : Ultrafilter (ℕ × ℕ)}
    {A : Frame P (V : Filter ℕ)} {H : Sector P Γ} {k : Label Γ} {m : ℕ}
    {D : Label Γ → Requirement P (V : Filter ℕ) u} {K : Motion P}
    {T : H.Family (Ratio.frame A K) D}

theorem transported_tests (hr : Heat.Regular A u)
    (ha : Boundary.Access A u) (hd : Boundary.Magnetic r hν id A)
    (hg : Detection.Mixing.RegularHeat P) (hS : IsRawField S)
    (ht : 0 < t) (hv : 0 < v) (hs : 0 < outsideRadius w s)
    (hl : (L : Filter (ℕ × ℕ)) ≤ atTop.curry (V : Filter ℕ)) (hu : (V : Filter ℕ) ≤ atTop)
    (he : Ready T k m) (hf : Fields T) (hx : 0 < x) (hy : 0 < y) (hy' : y < t)
    (hm : 2*((x+y)/2) < far m) (z : Γ) :
    Tests h L Prod.snd t w s v (fun i => transported T k m (t+(x-y)/2) ((x+y)/2) i z) := by
  have hj := tendsto_snd.mono_left (hl.trans curry_le_prod)
  have hδ : 0 < (x+y)/2 := by positivity
  have hw := transported_slots he hr.grows hδ hm hl (t+(x-y)/2) z
  exact Sides.tests (hr.pullback hg hj) (ha.pullback hj) (hd.pullback hj)
    hS ht hv hs (hj.mono_right hu) hx hy
    (Slots.sides (v := t+(x-y)/2) h (hj.mono_right hu) ht hx hy (by linarith)
      hδ (by ring) (by ring) hw)
    (transported_mass he hr.grows hδ hm hl hf _ z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
