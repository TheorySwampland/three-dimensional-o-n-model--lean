module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Key

/-! The transported experiment accepts every pair of finite
magnetic records on opposite sides of the cut. This includes the
vacuum experiment and allows arbitrary off-plane angular readings. -/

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

theorem Slots.accepts (hr : Heat.Regular C (u ∘ j))
    (ha : Boundary.Access C (u ∘ j)) (hd : Boundary.Magnetic r hν j C)
    (hS : IsRawField S) (ht : 0 < t) (hw : 0 < w) (hs : 0 < outsideRadius w s)
    (hj : Tendsto j U atTop) (hδ : 0 < δ)
    (he : Slots U (u ∘ j) (level t u ∘ j) δ M)
    (hm : ∃ q > (0:ℝ), Tendsto (fun i => ((fieldMeasure (M i)).mass:ℝ)) U (𝓝 q)) :
    Forward.Accepts h U j t w s M := by
  obtain ⟨A,B,d,hA,hB,hp⟩ := he
  refine Forward.accepts_of_products hS hj ?_
  intro a ha' X Y hX hY h₁ h₂ Z hm' hb hz hZ
  let c := min (a/2) (δ/4)
  have hc : 0 < c := by unfold c; positivity
  have hca : c < a := (min_le_left _ _).trans_lt (half_lt_self ha')
  have hcd : 2*c ≤ δ := by linarith only [show c ≤ δ/4 from min_le_right _ _,hδ]
  have hx := panels h hj ht hw hc hca true hX h₁
  have hy := panels h hj ht hw hc hca false hY h₂
  have hw' : 0 < 3*w := by positivity
  obtain ⟨x,hx'⟩ := hr.point hc hw' hδ hcd hA hx
  obtain ⟨y,hy'⟩ := hr.point hc hw' hδ hcd hB hy
  exact normalize_response hp hm (response ha hd hS ht hs hj hm' hb hz hZ
    (hA.inward hr.grows hδ hx) (hB.inward hr.grows hδ hy) hx' hy')

open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Delete.Exterior (Motion)
open Axial (far)

variable {Γ : Type*} [AddCommGroup Γ] {V : Ultrafilter ℕ} {L : Ultrafilter (ℕ × ℕ)}
    {A : Frame P (V : Filter ℕ)} {H : Sector P Γ} {k : Label Γ} {m : ℕ}
    {D : Label Γ → Requirement P (V : Filter ℕ) u} {K : Motion P}
    {T : H.Family (Ratio.frame A K) D}

theorem transported_accepts (hr : Heat.Regular A u)
    (ha : Boundary.Access A u) (hd : Boundary.Magnetic r hν id A)
    (hg : Detection.Mixing.RegularHeat P) (hS : IsRawField S)
    (ht : 0 < t) (hw : 0 < w) (hs : 0 < outsideRadius w s)
    (hl : (L : Filter (ℕ × ℕ)) ≤ atTop.curry (V : Filter ℕ)) (hu : (V : Filter ℕ) ≤ atTop)
    (he : Ready T k m) (hf : Fields T) (hδ : 0 < δ) (hm : 2*δ < far m) (z : Γ) :
    Forward.Accepts h L Prod.snd t w s (fun i => transported T k m t δ i z) := by
  have hj := tendsto_snd.mono_left (hl.trans curry_le_prod)
  exact Slots.accepts (hr.pullback hg hj) (ha.pullback hj) (hd.pullback hj)
    hS ht hw hs (hj.mono_right hu) hδ (transported_slots he hr.grows hδ hm hl t z)
    (transported_mass he hr.grows hδ hm hl hf t z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
