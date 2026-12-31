module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Band

/-! Keep all original remote letters and integrate out the inner
report by replacing its kernel. A visit of the original tree suffices
for every such replacement, uniformly in the microscopic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory Filter
open NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (error)
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Meet.Separation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

section
open Critical
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (annular)

theorem active {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n m : ℕ} {P Q : Sensor A c L} {δ : ℝ}
    (hp : P.Small n (domain n) δ)
    (he : ∀ σ i, i ∉ box m → P.read σ i = Q.read σ i) :
    Q.Small n (domain n \ box (m+3)) δ := by
  have hh : Q.Close P (domain n \ box (m+3)) 0 := by
    intro v hv i hi
    have hvi := (Block.mem_move_box v i 3).mp hi
    have him : i ∉ box m := by
      intro hx
      apply (Finset.mem_sdiff.mp hv).2
      rw [mem_box_norm,Nat.cast_add,add_comm]
      exact (norm_le_norm_sub_add v i).trans
        (add_le_add ((norm_sub_rev v i).trans_le hvi) (mem_box_norm.mp hx))
    simp [Sensor.distance,he _ _ him]
  have hs : P.Small n (domain n \ box (m+3)) δ := fun v hv => hp v (Finset.mem_sdiff.mp hv).1
  simpa only [mul_zero,add_zero] using hh.small le_rfl hs

end
open Chain.Scale.Report.Gain.Carrier (annular)
set_option maxHeartbeats 800000 in
theorem separated (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Measure (Site → H)} [IsProbabilityMeasure q]
        {r k m n N : ℕ} {K P : Site → Word H r → Law A},
        k ≤ combine m r → m ≤ n → n ≤ N → Visits ν q id K n δ →
        (∀ i, i ∉ box m → K i = P i) →
        Stress.Fixed.Gap.Report.error (pair P q) (Recovery.Layer.Band.Tree.word k Prod.fst) (remote r n N) (Recovery.Layer.Band.Tree.word n Prod.snd) ≤
          C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := annular hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A H _ _ _ _ _ _ _ _ q _ r k m n N K P hk hm hn hv he
  obtain ⟨a,L,Q,hq,hs⟩ := hv N hn
  let μ' (i : ℕ) := Meet.Separation.sample (Recovery.Layer.Band.Tree.one (Q i) r P) (Recovery.Layer.Band.Tree.root hk) N n ν
  have : ∀ i, IsProbabilityMeasure (μ' i) := fun _ => Meet.Separation.sample_probability ..
  refine finite_limit (μ' := μ') (x' := fun _ p => p.2.1) (z' := fun _ p => p.2.2)
    (R' := fun _ => Prod.fst) (word_measurable k measurable_fst) (measurable_remote r n N)
    (word_measurable n measurable_snd)
    (fun _ => ⟨measurable_snd.fst,measurable_snd.snd,measurable_fst⟩) ?_ ?_
  · intro p
    simp only [observed,show (fun a : Word A n × Word H k × Word A n ×
        Meet.Separation.Outside (Word H r) n N => (a.1,a.2.1,a.2.2)) = id from rfl,Measure.map_id]
    exact Meet.Separation.limit P q ν Q hm hn hk hq p
  filter_upwards [hs] with i hi
  let A₀ := (Recovery.Layer.Band.Tree.one (Q i) r P).output
  have h₀ : A₀.Small n (domain n) 1 :=
    fun v _ => (le_abs_self _).trans ((A₀.average_test n v).mean _)
  apply h (m := m) (n := n) (Meet.Separation.model (m := m) (n := n) (Recovery.Layer.Band.Tree.one (Q i) r P) (Recovery.Layer.Band.Tree.root hk) N ν h₀)
    measurable_snd.fst measurable_snd.snd measurable_fst
  change (Recovery.Layer.Band.Tree.one (Q i) r P).output.Small n (domain n \ box (m+3)) δ
  refine active (P := (Recovery.Layer.Band.Tree.one (Q i) r K).output) (Q := A₀) (m := m) hi (fun σ v hv => ?_)
  change ((grouped (Q i) r).read σ v).bind (K v) =
    ((grouped (Q i) r).read σ v).bind (P v)
  rw [he v hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
