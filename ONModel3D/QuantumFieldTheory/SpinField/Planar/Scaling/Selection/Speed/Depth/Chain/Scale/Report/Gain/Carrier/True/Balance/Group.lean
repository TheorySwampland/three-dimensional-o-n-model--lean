module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Journey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Grouping commutes with the limit of the uncentered corner vectors.
The limit is the actual posterior of their block sum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (drop rule)
open Real (exp)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem block_sum {A : Type} [MeasurableSpace A] {q : Letters A} (hh : Homogeneous q) (m : ℕ)
    (V : Hilbert q) : blockSum hh m V = ∑ u ∈ box m, translate hh u V := by
  rw [blockSum_apply,← sum_attach (box m)]
  rfl

theorem grouped_limit (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {m L : ℕ} {K : Channel (width m) A} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)}
      {p q : Letters A} {κ κ' δ δ' : ℝ}
      (h : Reported ν p O κ δ) (h' : Reported ν q P κ' δ') (hh' : Homogeneous q)
      (hc : Meet.Mixing.Interior K) (hk : K.push q = p),
      Tier.Under (grouped P m) O (rule hc) → δ' ≤ δ₀ → ∀ {V : Hilbert q},
      Tendsto (fun R => h'.vector (Tier.corner P R)) atTop (𝓝 V) →
      Tendsto (observed h (grouped P m) (rule hc)) atTop
        (𝓝 (advance hh' h'.entries_pos hk V)) := by
  obtain ⟨δ₀,hδ₀,hun⟩ := Tier.uneven hν
  refine ⟨δ₀,hδ₀,?_⟩
  intro A _ _ _ _ m L K P O p q κ κ' δ δ' h h' hh' hc hk hu hδ V hV
  obtain ⟨C,hC,d,hd,hun⟩ := hun κ' h'.positive h'.one
  let E := Meet.Reading.Reverse.posterior (Hilbert.sample q h'.entries_pos) hk
  let b (R : ℕ) : Site := fun _ => (2*m+1)*(R:ℤ)+m
  let X (u : Site) (R : ℕ) := h'.vector fun x => cut P x 0 (b R - u)
  have hmem (u : Site) (hu : u ∈ box m) (j : Fin 3) := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hu j
  have hpart (u : Site) (hu : u ∈ box m) : Tendsto (X u) atTop (𝓝 V) := by
    have hR : Tendsto (fun R : ℕ => (2*m+1)*R) atTop atTop :=
      tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R (by omega)) tendsto_id
    have he : Tendsto (fun R => X u R - h'.vector (Tier.corner P ((2*m+1)*R))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℕ => (6*m : ℕ)*(C*exp (-(d*((2*m+1)*R : ℕ))))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with R hR
        have hb (j : Fin 3) : (((2*m+1)*R : ℕ):ℤ) ≤ (b R - u) j ∧
            (b R - u) j ≤ (((2*m+1)*R : ℕ):ℤ)+2*m := by
          have := hmem u hu j
          simp only [b,Pi.sub_apply]
          push_cast
          constructor <;> linarith
        refine (hun h' hδ _ ((2*m+1)*R) _ (hR.trans (Nat.le_mul_of_pos_left R (by omega)))
          (fun j => (hb j).1) rfl).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hj (j : Fin 3) : ((b R - u) j - (((2*m+1)*R : ℕ):ℤ)).toNat ≤ 2*m := by
          have := hb j
          omega
        have ht := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => hj j
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
        exact_mod_cast ht.trans_eq (by ring)
      · have h₂ : Tendsto (fun N : ℕ => d*(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hd
        simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp h₂).comp hR).const_mul C).const_mul (((6*m : ℕ)):ℝ)
    have ht := he.add (hV.comp hR)
    rw [zero_add] at ht
    exact ht.congr fun R => sub_add_cancel _ _
  have hsen : Tendsto (fun R => ∑ u ∈ box m, translate hh' u (X u R)) atTop (𝓝 (blockSum hh' m V)) := by
    rw [block_sum]
    exact tendsto_finsetSum _ fun u hu => ((translate hh' u).continuous.tendsto _).comp (hpart u hu)
  refine ((E.continuous.tendsto _).comp hsen).congr fun R => ?_
  let H (x : Site → A) (σ : Ω) := ∑ u ∈ box m, cut P x u (b R) σ
  have hcut (u : Site) (hu : u ∈ box m) : Local (combine R m) fun x => cut P x u (b R) := by
    refine local_cut h'.positive h'.floor h'.one fun j => ?_
    have := hmem u hu j
    simp only [b,combine,width]
    push_cast
    have h₀ : 0 ≤ (R:ℤ)*(2*m+1) := by positivity
    constructor <;> linarith
  have hH : Local (combine (R+1+R) m) H := (Local.sum (box m) hcut).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have hx : h'.vector H = ∑ u ∈ box m, translate hh' u (X u R) := by
    unfold H
    rw [h'.vector_sum (box m) hcut]
    refine sum_congr rfl fun u hu => ?_
    have h₁ := cut_carry (P := P) h'.repeated u (b R - u)
    rw [add_sub_cancel] at h₁
    rw [h₁]
    refine h'.vector_carry hν hh' (n := combine R m + m) (local_cut h'.positive h'.floor h'.one fun j => ?_) u
    have := hmem u hu j
    simp only [b,combine,width,Pi.sub_apply,Pi.zero_apply]
    push_cast
    have h₀ : 0 ≤ (R:ℤ)*(2*m+1) := by positivity
    constructor <;> linarith
  change E (∑ u ∈ box m, translate hh' u (X u R)) = _
  rw [← hx]
  refine (Tier.transfer h h' hc hk hu hH).symm.trans ?_
  exact congrArg (fun F => h.vector (drop (grouped P m) O (rule hc) (R+1+R) F))
    (funext fun z => funext fun σ => (Tier.corner_group P R z σ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
