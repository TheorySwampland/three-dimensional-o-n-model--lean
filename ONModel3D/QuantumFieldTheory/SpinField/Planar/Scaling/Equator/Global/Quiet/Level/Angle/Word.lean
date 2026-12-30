module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Schedule

/-! An averaged mark applied to the limit of a word converges to the vector of
the longer word. The cutoff of the mark is removed last. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Vacuum (moment pairing reverseAdjoint)
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (letter_total)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

private theorem list_get {α β : Type*} (l : List α) (f : α → β) :
    List.ofFn (fun i => f (l.get i)) = l.map f := by
  rw [show (fun i => f (l.get i)) = f ∘ l.get from rfl,← List.map_ofFn,List.ofFn_get]

private theorem list_fst {α β : Type*} (l : List α) (g : β) :
    (l.map fun c => (c,g)).map Prod.fst = l := by
  rw [List.map_map]
  exact List.map_id l

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)}

local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ in
/-- Words with separate growing cutoffs have the Wightman inner products. -/
theorem schedule_pair (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (u v : List (Mark hM.1 × (ℕ → ℕ))) (hu' : ∀ b ∈ u, Tendsto b.2 atTop atTop)
    (hv' : ∀ b ∈ v, Tendsto b.2 atTop atTop) :
    Tendsto (fun n => ⟪schedule H n u (vacuum Q),schedule H n v (vacuum Q)⟫_ℂ) atTop
      (𝓝 ⟪A.vector ((u.map Prod.fst).map Mark.entry),A.vector ((v.map Prod.fst).map Mark.entry)⟫_ℂ) := by
  rw [← Projection.Reeh.pairing_vector hr had hw,pairing,reverse_entry,← List.map_append,
    ← List.map_reverse,← List.map_append,List.map_map]
  let w := u.reverse ++ v
  have hw' (b) (hb : b ∈ w) : Tendsto b.2 atTop atTop := by
    rcases List.mem_append.mp hb with h | h
    · exact hu' b (List.mem_reverse.mp h)
    · exact hv' b h
  have h := mark_limit r hν hS ha hl hn hu hv ht he hp hQ hM (fun i => (w.get i).1)
    (fun n i => ((w.get i).2 n:ℝ)+1) (fun n i => level_pos _)
    (fun n i => le_add_of_nonneg_left (Nat.cast_nonneg _))
    (fun i => level_top.comp (hw' _ (List.get_mem w i)))
  rw [list_get w fun b => b.1.entry] at h
  refine h.congr fun n => ?_
  rw [list_get w fun b => b.1.pulse H (level_pos (b.2 n))]
  change ⟪vacuum Q,schedule H n (u.reverse ++ v) (vacuum Q)⟫_ℂ = _
  rw [schedule_append,← schedule_star]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

include hp hQ in
/-- The averaged marks prepend their letter to every Wightman word. -/
theorem pulse_word [CompleteSpace E] (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (T : Traces hM.1) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) (b : Mark hM.1) (u : List Letter) :
    Tendsto (fun n => b.pulse H (level_pos n) (I (A.vector (u.map Letter.entry)))) atTop
      (𝓝 (I (A.vector (b.entry :: u.map Letter.entry)))) := by
  let f (w : List Letter) : List (Mark hM.1) := w.map fun b => Mark.ofSlice T b.asWindow
  have hf (w : List Letter) : (f w).map Mark.entry = w.map Letter.entry := by
    simp only [f,List.map_map]
    rfl
  have hlim (w : List Letter) : Tendsto (fun n => product H n (f w) (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))) := by
    refine (hI w).congr fun n => ?_
    rw [← T.productWindow_asWindow,← product_slice]
    simp only [f,List.map_map]
    rfl
  let x := I (A.vector (u.map Letter.entry))
  let a := A.vector (b.entry :: u.map Letter.entry)
  let B (n : ℕ) := b.pulse H (level_pos n)
  have hchoose (n : ℕ) : ∃ m ≥ n, ‖product H m (f u) (vacuum Q) - x‖ ≤ ((n:ℝ)+1)⁻¹ * (‖B n‖+1)⁻¹ := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp (hlim u)
    exact ((eventually_ge_atTop n).and (h.eventually_le_const (by positivity))).exists
  choose m hm hsmall using hchoose
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  let w : List (Mark hM.1 × (ℕ → ℕ)) := (b,id) :: (f u).map fun c => (c,m)
  let q (n : ℕ) := schedule H n w (vacuum Q)
  have hq (n : ℕ) : q n = B n (product H (m n) (f u) (vacuum Q)) := by
    change (b.pulse H (level_pos n) * schedule H n ((f u).map fun c => (c,m))) (vacuum Q) = _
    rw [schedule_same]
    rfl
  have hwt : ∀ c ∈ w, Tendsto c.2 atTop atTop := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact tendsto_id
    · obtain ⟨d,-,rfl⟩ := List.mem_map.mp hc
      exact hm'
  have hwa : A.vector ((w.map Prod.fst).map Mark.entry) = a := by
    simp only [w,List.map_cons,List.map_map]
    change A.vector (b.entry :: (f u).map Mark.entry) = _
    rw [hf]
  have hnorm : Tendsto (fun n => ‖q n‖) atTop (𝓝 ‖a‖) := by
    have h := schedule_pair r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw w w hwt hwt
    rw [hwa] at h
    have h₂ := ((Complex.continuous_re.tendsto _).comp h).sqrt
    have hz (y : space Q) : Real.sqrt (⟪y,y⟫_ℂ).re = ‖y‖ :=
      (norm_eq_sqrt_re_inner (𝕜 := ℂ) y).symm
    have hz' : Real.sqrt (⟪a,a⟫_ℂ).re = ‖a‖ := (norm_eq_sqrt_re_inner (𝕜 := ℂ) a).symm
    rw [hz'] at h₂
    exact h₂.congr fun n => hz _
  have hweak (v : List Letter) : Tendsto (fun n => ⟪I (A.vector (v.map Letter.entry)),q n⟫_ℂ) atTop
      (𝓝 ⟪A.vector (v.map Letter.entry),a⟫_ℂ) := by
    refine fixed_left (hlim v) hnorm ?_
    have h := schedule_pair r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw
      ((f v).map fun c => (c,id)) w (fun c hc => by
        obtain ⟨d,-,rfl⟩ := List.mem_map.mp hc
        exact tendsto_id) hwt
    rw [hwa,list_fst,hf] at h
    refine h.congr fun n => ?_
    rw [schedule_same]
    rfl
  have hs := strong_of_total (letter_total hr had hw hM.2.2.2.1) I hweak hnorm
  have hz : Tendsto (fun n => B n x - q n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_inv_atTop_zero.comp level_top)
    rw [hq,← map_sub,Function.comp_apply]
    refine ((B n).le_opNorm _).trans ?_
    rw [norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left (hsmall n) (norm_nonneg _)).trans ?_
    have hB : ‖B n‖ * (‖B n‖+1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
    calc
      _ = ((n:ℝ)+1)⁻¹ * (‖B n‖ * (‖B n‖+1)⁻¹) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hB
  have h := hz.add hs
  rw [zero_add] at h
  exact h.congr fun n => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
