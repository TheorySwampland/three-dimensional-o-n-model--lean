module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Projection

/-! Convergence on finitely many radial tests implies convergence on all moving samples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}


theorem Limit.state (hx : m.Limit r l x) {n : ℕ} {X : Config 2 n}
    (hX : Good X) (c : Fin n → Fin 2) {v : ℕ → Fin n → Site}
    (hv : Tendsto (fun i => m.atSite i ∘ v i) atTop (𝓝 X)) :
    Tendsto (fun i => l i (Heat.Component.test (m.unit r i) c (v i))) atTop
      (𝓝 ⟪x,Stress.Insertion.Radial.state (magneticExtension r.K) Δ c X⟫_ℝ) := by
  have ht := hx (hX.word c) v hv
  rw [vector_eq_state] at ht
  exact ht

include hd

theorem rebuild (hl : AtCentre m.u m.β l) {ι : Type} [Fintype ι] (w : ι → Word)
    (hx : x ∈ Band (magneticExtension r.K) Δ 3)
    (hf : ∀ a, ∃ c : ι → ℝ, vector (magneticExtension r.K) Δ a -
      combine w c (vector (magneticExtension r.K) Δ) ∈ (Band (magneticExtension r.K) Δ 3)ᗮ)
    (hw : ∀ j, Tendsto (fun i => l i (m.sample r (w j) (m.round (w j)) i)) atTop
      (𝓝 ⟪x,vector (magneticExtension r.K) Δ (w j)⟫_ℝ)) : m.Limit r l x := by
  intro a z hz
  obtain ⟨c,hc⟩ := hf a
  let u : Option ι → Word := fun i => i.elim a w
  let t : Option ι → ℝ := fun i => i.elim 1 (fun j => -c j)
  let f : ∀ j, ℕ → Fin (u j).length → Site
    | none => z
    | some j => m.round (w j)
  have hu : ∀ i, m.Tracks (u i) (f i) := by
    rintro (_|j)
    · exact hz
    exact m.tracks_round _
  have hp : combine u t (vector (magneticExtension r.K) Δ) ∈
      (Band (magneticExtension r.K) Δ 3)ᗮ := by
    simpa only [combine,Fintype.sum_option,u,t,Option.elim,one_smul,neg_smul,
      Finset.sum_neg_distrib,← sub_eq_add_neg] using hc
  have hv := m.packet_vanish r hd (hl.power m.pos) hl.reader le_rfl
    (by norm_num : (0:ℝ) ≤ 3) (by norm_num) hu hp
  simp only [Fintype.sum_option,u,t,f,Option.elim,one_mul,neg_mul,Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at hv
  have he := Submodule.inner_right_of_mem_orthogonal hx hc
  simp only [combine,inner_sub_right,inner_sum,real_inner_smul_right,sub_eq_zero] at he
  have ht := hv.add (tendsto_finsetSum Finset.univ fun j _ => (hw j).const_mul (c j))
  rw [zero_add,← he] at ht
  exact ht.congr fun i => sub_add_cancel _ _

/-- A single subsequence suffices for every radial point and color. -/
theorem subsequence (hl : Regularity m.u m.β l) :
    ∃ (v : ℕ → ℕ) (hv : StrictMono v) (x : Magnetic r.K Δ),
      Eigen (magneticExtension r.K) Δ (95/32) x ∧ Intrinsic x ∧
      (m.reindex hv).Limit r (l ∘ v) x := by
  let W := Ultrafilter.of (atTop : Filter ℕ)
  have hW : (W : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨x,hx,ht⟩ := m.eigen_reading r hd hl.centre hW
  have : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ 3) := hd.finite _
  obtain ⟨B,w,hf⟩ := spanning_words (Band (magneticExtension r.K) Δ 3)
    (vector (magneticExtension r.K) Δ)
  obtain ⟨v,hv,hg⟩ := m.finite_samples r hW ht w
  exact ⟨v,hv,x,hx,m.intrinsic r hd hl hW ht hx,
    (m.reindex hv).rebuild r hd (hl.reindex hv.tendsto_atTop).centre w
      (band_mono (by norm_num : (95:ℝ)/32 ≤ 3) hx.band) hf hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
