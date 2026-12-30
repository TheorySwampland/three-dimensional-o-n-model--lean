module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Build

/-! A finite angular trial for the inserted pair. Choose the
envelope threshold before choosing the accuracy and the two
alphabets. Their sizes do not enter the final estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open Turn (center level)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι}

theorem trial (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j (W : Filter ι) atTop)
    (hw : 0 < w) (ht : 16*w < t) (hs : Turn.Regular Q w s)
    (hi : Turn.insideRadius w s < w)
    (ho : 5*w/2 < Turn.outsideRadius w s) (ho' : Turn.outsideRadius w s < 3*w)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hp : Accepts h W j t w s P)
    (hz : ∀ᶠ i in (W : Filter ι), DependsOn (P i).source
      (Collar.table h (ball (center t) (w/2)) (j i)))
    (he : Dominates W (fun i => (Collar.table h (ball (center t) (w/2)) (j i))ᶜ)
      (fun _ => vacuum) (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    Patch.Trial h W j t (Turn.face h t w s ∘ j) (Turn.remote h t w ∘ j)
      (Turn.bandAt h t w s ∘ j) (Turn.extended t u ∘ j) P := by
  have ht' : 0 < t := by linarith
  have h₀ : ∀ᶠ i in (W : Filter ι),
      DependsOn (unitSource (P i)) (Region.chamber t u w (j i) : Set Site) := by
    filter_upwards [hz,hj.eventually (Region.interior h hw ht')] with i hx hy
    exact fun _ _ e => congrArg (· / (‖(P i).X * (P i).Y‖ + 1)) (hx.mono hy e)
  intro ε hε
  obtain ⟨M,hM,hcap⟩ := refresh_tail (I := Region.chamber t u w ∘ j) hm
    (h₀.and (hj.eventually (Region.rim_exterior h hw ht'))) he (by positivity : 0 < ε/4)
  let d := min 1 (ε/(16*M))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : M * (8*d) ≤ ε/2 := by
    have ha := (le_div_iff₀ (by positivity : 0 < 16*M)).mp
      (min_le_right 1 (ε/(16*M)))
    unfold d
    linarith only [ha]
  have hu : (W.map j : Filter ℕ) ≤ atTop := hj
  have hmj : Tendsto j (W : Filter ι) (W.map j : Filter ℕ) := tendsto_map
  obtain ⟨q⟩ := finite h hu hν hS hQ hw ht ho ho' hd (min_le_left ..)
  obtain ⟨ρ,hρ,π,G,hπ,hl,hG,hg,ht₁⟩ := Recovery.Block.Coupling.exists_coupling hS h.limit.1
  have r : Collar.Sample h ρ π G := ⟨fun n => ⟨hπ n,hl n⟩,⟨hG,hg⟩,
    fun n => (lattice_scaled hS (probeUnit ν S p) (Window.mesh h n)).1,ht₁⟩
  refine ⟨q.count,fun v i => q.output (j i) v,fun v i => (q.split hS (j i)).1 v,
    fun i => (q.split hS (j i)).2,q.inner hs hw ht ho' r hν hS hQ hj hm hp,?_⟩
  filter_upwards [hm,h₀,hcap,hmj.eventually q.forecast,
    hj.eventually (q.exterior hS hw ht'),hj.eventually (Region.table h ht' hw ht hi ho)]
    with i hm' hu' hc hf hw' hr X hx hd'
  have hd₀ := Region.observed h t hi (by linarith : w < Turn.outsideRadius w s) (j i)
  have hf' : Forecast (Region.localSet h t w s (j i)) (Turn.bandAt h t w s (j i))
      (Region.distant h t w s (j i)) (q.output (j i)) (8*d) := hf
  refine (hr.full hm' hu' hf' (q.split hS (j i)) hw' Set.sdiff_subset hd₀ hM X hx hd').trans_lt ?_
  exact (add_lt_add_of_le_of_lt hsmall (mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ) < 2))).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
