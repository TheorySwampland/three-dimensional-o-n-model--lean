module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Explicit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Uneven
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Flight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true potential of the next level. It is the posterior of the block
sum of the true potential of this level, plus a slim vector, a constant
and unit shift differences of slim vectors. The flight of stairs between
the words of a cell and the next letter is a hypothesis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root (Block.center Block.width)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Meet.Mixing (Interior)
open Real (exp)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

theorem Glides.neg {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {d D : ℝ} {V : Hilbert p} {hh : Homogeneous p} (hk : 1 ≤ k)
    (h : Glides hh hp k d D V) : Glides hh hp k d D (-V) := by
  obtain ⟨c,B,hB,he⟩ := h
  refine ⟨-c,fun j => -B j,fun j => (hB j).neg hk,?_⟩
  rw [he,neg_add,neg_smul,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [map_neg]
  abel

/-- A function of the spins alone is not changed by the average over letters. -/
theorem drop_spins {Z B : Type} [Fintype Z] [Fintype B] [Nonempty Z] {L : ℕ} {D : Sensor Z 0 L} {O : Sensor B 0 L}
    {J : Z → B → ℝ} (h : Under D O J) (n : ℕ) (X : Ω → ℝ) : drop D O J n (fun _ => X) = fun _ => X := by
  funext w σ
  rw [drop,← sum_mul,odds_words h,one_mul]

theorem ascent {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∀ (m n : ℕ) (B : ℕ → ℝ), (∀ k, 0 ≤ B k) →
      ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L : ℕ}
        {K : Channel (Block.width m) A} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)} {p q : Letters A} {δ : ℝ}
        (h : Reported ν p O κ δ) (h' : Reported ν q P κ δ) (hh : Homogeneous p) (hh' : Homogeneous q)
        (hc : Interior K) (hk : K.push q = p), Flight ν p O κ δ n (grouped P m) (rule hc) → δ ≤ δ₀ → 1 ≤ L →
        Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
        ∀ {U : Hilbert p} {V : Hilbert q},
        Tendsto (fun R => h.vector (rung O (level ν (combine m L) (gen (combine m L))) R)) atTop (𝓝 U) →
        Tendsto (fun R => h'.vector (rung P (level ν L (gen L)) R)) atTop (𝓝 V) →
        ∃ Z W : Hilbert p, Slim h.entries_pos (2*k) d D Z ∧ Glides hh h.entries_pos (2*k) d D W ∧
          U - Meet.Reading.Reverse.posterior (Hilbert.sample q h'.entries_pos) hk
            (∑ u ∈ box m, translate hh' u V) = Z + W := by
  obtain ⟨δ₁,hδ₁,hfl⟩ := flight hν
  obtain ⟨δ₂,hδ₂,hsp⟩ := spin_glide hν
  obtain ⟨δ₃,hδ₃,hun⟩ := uneven hν
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),fun κ hκ hκ' k hk m n B hB => ?_⟩
  obtain ⟨d₁,hd₁,D₁,hD₁,hfl⟩ := hfl κ hκ hκ' k hk
  obtain ⟨d₂,hd₂,D₂,hD₂,hsp⟩ := hsp k hk m B hB
  obtain ⟨C₃,hC₃,d₃,hd₃,hun⟩ := hun κ hκ hκ'
  have hk' : 1 ≤ 2*k := by omega
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,n*D₁+D₂,by positivity,?_⟩
  intro A _ _ _ _ L K P O p q δ h h' hh hh' hc hpq f hδ hL ht U V hU hV
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  obtain ⟨e₂,e₃⟩ := le_min_iff.mp e₂
  obtain ⟨Z,W,hZ,hW,hZW⟩ := hfl h hh e₁ f
  have hS := hsp h hh e₂ hL ht
  let Jp := level ν (combine m L) (gen (combine m L))
  let Jq := level ν L (gen L)
  let S := fun (_ : Site → A) (σ : Ω) => Jp σ - ∑ u ∈ box m, Jq (StatisticalMechanics.shift (Block.center 0 L u) σ)
  refine ⟨Z,W + -h.vector S,hZ.mono (min_le_left _ _) (le_add_of_nonneg_right hD₂.le),
    (hW.mono (min_le_left _ _) le_rfl).add hk' ((hS.neg hk').mono (min_le_right _ _) le_rfl),?_⟩
  let E := Meet.Reading.Reverse.posterior (Hilbert.sample q h'.entries_pos) hpq
  let b (R : ℕ) : Site := fun _ => (2*m+1)*(R:ℤ)+m
  let H (R : ℕ) := fun (x : Site → A) (σ : Ω) => ∑ u ∈ box m, cut P x u (b R) σ
  have hu := f.under
  obtain ⟨hpm,Mp,hpb⟩ := level_measurable ν (combine m L) (gen_supported (combine m L))
  obtain ⟨hqm,Mq,hqb⟩ := level_measurable ν L (gen_supported L)
  have hJp : Local 0 fun _ : Site → A => Jp := local_spins hpm hpb
  have hJq : Local 0 fun _ : Site → A => Jq := local_spins hqm hqb
  have hmem (u : Site) (hu : u ∈ box m) (j : Fin 3) := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hu j
  have hcut (R : ℕ) (u : Site) (hu : u ∈ box m) : Local (combine R m) fun x => cut P x u (b R) := by
    refine local_cut h'.positive h'.floor h'.one fun j => ?_
    have := hmem u hu j
    simp only [b,combine,Block.width]
    push_cast
    have h₀ : 0 ≤ (R:ℤ)*(2*m+1) := by positivity
    constructor <;> linarith
  have hH (R : ℕ) : Local (combine (R+1+R) m) (H R) := (Local.sum (box m) (hcut R)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have hdrop (R : ℕ) : h.vector (drop (grouped P m) O (rule hc) (R+1+R) (corner (grouped P m) R)) = E (h'.vector (H R)) := by
    rw [← transfer h h' hc hpq hu (hH R)]
    exact congrArg (fun X => h.vector (drop (grouped P m) O (rule hc) (R+1+R) X))
      (funext fun z => funext fun σ => corner_group P R z σ)
  have hspin : E (∑ u ∈ box m, translate hh' u (h'.vector fun _ => Jq)) =
      h.vector fun _ σ => ∑ u ∈ box m, Jq (StatisticalMechanics.shift (Block.center 0 L u) σ) := by
    have hl (u : Site) : Local 0 fun (_ : Site → A) σ => Jq (StatisticalMechanics.shift (Block.center 0 L u) σ) :=
      local_spins (hqm.comp (continuous_shift _).measurable) fun σ => hqb _
    have h₁ : ∑ u ∈ box m, translate hh' u (h'.vector fun _ => Jq) =
        h'.vector fun _ σ => ∑ u ∈ box m, Jq (StatisticalMechanics.shift (Block.center 0 L u) σ) := by
      rw [h'.vector_sum (box m) fun u _ => hl u]
      exact sum_congr rfl fun u _ => (h'.vector_carry hν hh' hJq u).symm
    rw [h₁]
    have h₂ := transfer h h' hc hpq hu (N := 0) ((Local.sum (box m) fun u _ => hl u).mono (Nat.zero_le (combine 0 m)))
    rw [← h₂]
    exact congrArg h.vector (drop_spins hu 0 _)
  have hpart (u : Site) (hu : u ∈ box m) :
      Tendsto (fun R : ℕ => h'.vector (fun x => cut P x 0 (b R - u)) - h'.vector fun _ => Jq) atTop (𝓝 V) := by
    have hR : Tendsto (fun R : ℕ => (2*m+1)*R) atTop atTop :=
      tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R (by omega)) tendsto_id
    have h₁ : Tendsto (fun R : ℕ => h'.vector (fun x => cut P x 0 (b R - u)) - h'.vector (corner P ((2*m+1)*R)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℕ => (6*m : ℕ)*(C₃*exp (-(d₃*((2*m+1)*R : ℕ))))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with R hR
        have hb (j : Fin 3) : (((2*m+1)*R : ℕ):ℤ) ≤ (b R - u) j ∧ (b R - u) j ≤ (((2*m+1)*R : ℕ):ℤ)+2*m := by
          have := hmem u hu j
          simp only [b,Pi.sub_apply]
          push_cast
          constructor <;> linarith
        refine (hun h' e₃ _ ((2*m+1)*R) _ (hR.trans (Nat.le_mul_of_pos_left R (by omega))) (fun j => (hb j).1) rfl).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hj (j : Fin 3) : ((b R - u) j - (((2*m+1)*R : ℕ):ℤ)).toNat ≤ 2*m := by
          have := hb j
          omega
        have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => hj j
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at this
        exact_mod_cast this.trans_eq (by ring)
      · have h₂ : Tendsto (fun N : ℕ => d₃*(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hd₃
        have h₃ := (((Real.tendsto_exp_neg_atTop_nhds_zero.comp h₂).comp hR).const_mul C₃).const_mul (((6*m : ℕ)):ℝ)
        simpa using h₃
    have h₂ := h₁.add (hV.comp hR)
    rw [zero_add] at h₂
    refine h₂.congr fun R => ?_
    have h₃ : h'.vector (rung P Jq ((2*m+1)*R)) = h'.vector (corner P ((2*m+1)*R)) - h'.vector fun _ => Jq :=
      h'.vector_sub (corner_local h'.positive h'.one h'.floor _).toLocal (hJq.mono (Nat.zero_le _))
    change _ + h'.vector (rung P Jq ((2*m+1)*R)) = _
    rw [h₃,sub_add_sub_cancel]
  have hHv (R : ℕ) : h'.vector (H R) = ∑ u ∈ box m, translate hh' u (h'.vector fun x => cut P x 0 (b R - u)) := by
    rw [h'.vector_sum (box m) (hcut R)]
    refine sum_congr rfl fun u hu => ?_
    have h₁ := cut_carry (P := P) h'.repeated u (b R - u)
    rw [add_sub_cancel] at h₁
    rw [h₁]
    refine h'.vector_carry hν hh' (n := combine R m + m) (local_cut h'.positive h'.floor h'.one fun j => ?_) u
    have := hmem u hu j
    simp only [b,combine,Block.width,Pi.sub_apply,Pi.zero_apply]
    push_cast
    have h₀ : 0 ≤ (R:ℤ)*(2*m+1) := by positivity
    constructor <;> linarith
  have hlim : Tendsto (fun R : ℕ => h.vector (rung O Jp R) - E (∑ u ∈ box m, translate hh' u
      (h'.vector (fun x => cut P x 0 (b R - u)) - h'.vector fun _ => Jq)) + h.vector S) atTop
        (𝓝 (U - E (∑ u ∈ box m, translate hh' u V) + h.vector S)) :=
    (hU.sub ((E.continuous.tendsto _).comp (tendsto_finsetSum _ fun u hu =>
      ((translate hh' u).continuous.tendsto _).comp (hpart u hu)))).add_const _
  have hSv : h.vector S = h.vector (fun _ => Jp) - E (∑ u ∈ box m, translate hh' u (h'.vector fun _ => Jq)) := by
    rw [hspin]
    exact h.vector_sub hJp (Local.sum (box m) fun u _ =>
      local_spins (hqm.comp (continuous_shift _).measurable) fun σ => hqb _)
  have he := tendsto_nhds_unique (hlim.congr fun R => ?_) hZW
  · rw [← add_assoc,← he]
    abel
  · have h₃ : h.vector (rung O Jp R) = h.vector (corner O R) - h.vector fun _ => Jp :=
      h.vector_sub (corner_local h.positive h.one h.floor _).toLocal (hJp.mono (Nat.zero_le _))
    rw [h₃,hSv,hdrop,hHv]
    simp only [map_sub,sum_sub_distrib]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
