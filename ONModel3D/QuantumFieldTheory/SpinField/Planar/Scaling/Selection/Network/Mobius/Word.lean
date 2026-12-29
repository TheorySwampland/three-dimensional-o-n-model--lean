module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Leg
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Words of separate points have finite prices. The constant only depends on
the separation of the points and on the length of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric MvPolynomial
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (WallGate.heatedPinning)
open Equator.Rigid (axialUnit)
open Collision (cell)
open scoped Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {ρ M R δ : ℝ} {S T : Table} {n : ℕ} {U : Set (Point 2)}

/-- One field at the center of a box has a finite price. -/
theorem leg_priced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l : Fin 2, Priced hν F p Q (X (l,(0 : Point 2))) ρ A := by
  obtain ⟨C,hC,hc⟩ := WallGate.heatedPinning Current.bounded_twist
  obtain ⟨A,hA,hl⟩ := Eliminate.Sample.leg hν hS hp hQ (show 0 < ρ/8 by positivity)
  refine ⟨C*A,by positivity,fun l m ε hε => ?_⟩
  let m' := m.shift 0 (ρ/8) (by positivity)
  have h₀ := hl m.vanishing m.law m'.scale
  have hz := (m.tracks 0 (Set.mem_univ _)).norm
  rw [norm_zero] at hz
  have hf := ((hz.add (m'.scale.const_mul 4)).add m.vanishing).eventually_lt m.scale
    (show 0 + 4*(ρ/8) + 0 < ρ by linarith only [hρ])
  filter_upwards [h₀,hf,m'.positive (by positivity),m.positive hρ] with i hi hf hr' hr
  have hb : IsBoundedObservable (fun σ : SpinConfiguration 2 =>
      (axialUnit hν (m.spacing i)).val * (σ 0).val l) := (Stress.Fixed.coordinate_bounded 0 l).smul _
  have hd : DependsOn (fun σ : SpinConfiguration 2 =>
      (axialUnit hν (m.spacing i)).val * (σ 0).val l) (box (m'.radius i) : Set Site) :=
    fun σ τ h => congrArg (fun x : Spin 2 => (axialUnit hν (m.spacing i)).val * x.val l)
      (h 0 (Finset.mem_coe.mpr (mem_box_norm.mpr (by simp))))
  have he : m.read hν (X (l,(0 : Point 2))) i = QFTInfra.LatticeMaximalCorrelation.shift
      (m.site i 0) (fun σ : SpinConfiguration 2 =>
        (axialUnit hν (m.spacing i)).val * (σ 0).val l) := by
    funext σ
    refine (eval_X _).trans ?_
    change _ = (axialUnit hν (m.spacing i)).val * (σ (m.site i 0 + 0)).val l
    rw [add_zero]
  rw [he]
  have hs := Current.Lattice.Sector.shift_prediction hC
    (fun n hn => (hc betaChi Threshold.betaChi_pos.le le_rfl n hn).1) hb hr' hd
    (v := m.site i 0) (s := m.radius i) ?_ hr
  · refine (hs.trans (mul_le_mul_of_nonneg_left (hi l) hC.le)).trans ?_
    linarith only [hε]
  have ha := (m.spacing i).property
  rw [show ‖position (m.spacing i) (m.site i 0)‖ = (m.spacing i).val * ‖m.site i 0‖ from
    norm_sample_site _ _] at hf
  have hf' : ‖m.site i 0‖ + 4 * (m'.radius i : ℝ) + 1 < m.radius i := by
    refine (mul_lt_mul_iff_right₀ ha).mp (lt_of_eq_of_lt ?_ hf)
    change _ = _ + 4 * ((m.spacing i).val * _) + _
    ring
  rw [Nat.cast_sub hr]
  push_cast
  linarith only [hf']

/-- Words of separate points have a price which only depends on the
separation and grows geometrically with the length. -/
theorem word_priced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ρ : ℝ} (s : Finset (Fin 2 × Point 2)), 0 < ρ →
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → 20*δ < dist v.2 w.2) → (∀ v ∈ s, ‖v.2‖ + 4*δ < ρ) →
      Priced hν F p Q (word s) ρ (A^s.card) := by
  obtain ⟨C,hC,hc⟩ := product hν
  obtain ⟨A,hA,hl⟩ := leg_priced hν hS hp hQ hδ
  refine ⟨C*A,by positivity,?_⟩
  intro ρ s hρ hs hn
  let e := s.equivFin.symm
  have hw : word s = ∏ i, place (e i).val.2 (X ((e i).val.1,(0 : Point 2))) := by
    rw [word,← Finset.prod_attach]
    refine (Equiv.prod_comp e (fun v : s => (X v.val : Table))).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [place,push_X,C_1,one_mul,zero_add]
  rw [hw]
  have h := hc hQ (fun i => (e i).val.2) (fun _ => δ) (fun _ => A)
    (fun i => X ((e i).val.1,(0 : Point 2))) hρ (fun _ => hδ) (fun i => ?_) (fun i j hij => ?_)
    (fun i => hn _ (e i).property) (fun i => hl _)
  · refine h.mono (le_of_eq ?_)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  · have he : (X ((e i).val.1,(0 : Point 2)) : Table) = word {((e i).val.1,0)} := by
      rw [word,Finset.prod_singleton]
    rw [he]
    exact clean_word (by simpa using hδ) (by simp)
  · have := hs _ (e i).property _ (e j).property
      fun he => hij (e.injective (Subtype.ext he))
    linarith only [this]

/-- Every clean table inside a box has a finite price. -/
theorem priced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 < ρ) (hT : T ∈ Clean (ball 0 ρ)) :
    ∃ M : ℝ, Priced hν F p Q T ρ M := by
  refine clean_induction (p := fun T => ∃ M : ℝ, Priced hν F p Q T ρ M) hT (fun s hs hi => ?_)
    ⟨0,?_⟩ (fun S T ⟨M,h₁⟩ ⟨N,h₂⟩ => ⟨M+N,h₁.add h₂⟩) (fun a T ⟨M,h⟩ => ⟨|a| * M,h.smul a⟩)
  · obtain ⟨δ,hδ,h₁,h₂⟩ : ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ s, ∀ w ∈ s, v ≠ w → 20*δ < dist v.2 w.2) ∧ ∀ v ∈ s, ‖v.2‖ + 4*δ < ρ := by
      have small (c d : ℝ) (hd : 0 < d) : ∀ᶠ δ : ℝ in 𝓝[>] 0, c*δ < d := by
        have hc : Tendsto (fun δ : ℝ => c*δ) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using
            ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
        exact hc.eventually_lt_const hd
      have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ s, ∀ w ∈ s, v ≠ w → 20*δ < dist v.2 w.2 := by
        refine (Finset.eventually_all s).mpr fun v hv => (Finset.eventually_all s).mpr fun w hw => ?_
        by_cases h : v = w
        · exact .of_forall fun _ hn => (hn h).elim
        exact (small 20 _ (dist_pos.mpr fun he => h (hi hv hw he))).mono fun _ h _ => h
      have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ s, ‖v.2‖ + 4*δ < ρ := by
        refine (Finset.eventually_all s).mpr fun v hv => ?_
        have := mem_ball_zero_iff.mp (hs v hv)
        exact (small 4 (ρ - ‖v.2‖) (sub_pos.mpr this)).mono fun δ h => by linarith only [h]
      obtain ⟨δ,h₁,h₂,hδ⟩ := (h₁.and (h₂.and self_mem_nhdsWithin)).exists
      exact ⟨δ,hδ,h₁,h₂⟩
    obtain ⟨A,_,hw⟩ := word_priced hν hS hp hQ hδ
    exact ⟨_,hw s hρ h₁ h₂⟩
  · intro m ε hε
    refine .of_forall fun i => ?_
    have h : prediction (0 : Observable) (m.radius i) = 0 := by
      have := Stress.Fixed.prediction_smul 0 (0 : Observable) (m.radius i)
      simpa only [zero_smul,abs_zero,zero_mul] using this
    rw [Mesh.read,sample_zero,h]
    linarith only [hε]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
