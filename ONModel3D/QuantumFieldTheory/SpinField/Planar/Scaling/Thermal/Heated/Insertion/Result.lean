module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Prepare

/-! One marked bond in the heated row has a limit against every separated
magnetic word, along moving sites, bonds, directions and doses. Two
sequences of data are compared on one rescaled pair of meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress (position)
open Exterior hiding insertion truncate
open Reheat.Reconstruction (ends)
open Heat.Sign (charge)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {u : ℕ → ℕ} {t : ℝ}
    {P Q : FieldLaw 2} {n : ℕ}

/-- A family of functions has one limit when any two sequences have
subsequences with a common limit. -/
theorem unify {D J : Type} [Nonempty J] (V : J → D → ℝ) (l : Filter D) [l.IsCountablyGenerated]
    (h : ∀ (j j' : J) (a a' : ℕ → D), Tendsto a atTop l → Tendsto a' atTop l →
      ∃ (φ φ' : ℕ → ℕ) (c : ℝ), StrictMono φ ∧ StrictMono φ' ∧
        Tendsto (fun i => V j (a (φ i))) atTop (𝓝 c) ∧
        Tendsto (fun i => V j' (a' (φ' i))) atTop (𝓝 c)) :
    ∃ c : ℝ, ∀ j, Tendsto (V j) l (𝓝 c) := by
  rcases l.eq_or_neBot with hl | hl
  · exact ⟨0,fun j => by rw [hl]; exact tendsto_bot⟩
  obtain ⟨a₀,ha₀⟩ := exists_seq_tendsto l
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨φ₀,_,c₀,hφ₀,_,h₀,_⟩ := h j₀ j₀ a₀ a₀ ha₀ ha₀
  refine ⟨c₀,fun j => tendsto_iff_seq_tendsto.mpr fun a ha => ?_⟩
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨φ,φ',c,_,hφ',h₁,h₂⟩ := h j j₀ (a ∘ k) (a₀ ∘ φ₀) (ha.comp hk)
    (ha₀.comp hφ₀.tendsto_atTop)
  refine ⟨φ,?_⟩
  rwa [tendsto_nhds_unique h₂ (h₀.comp hφ'.tendsto_atTop)] at h₁

/-- The inserted covariance as a function of the data. -/
def value (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (s : Fin n → Bool) (j : Fin 3)
    (a : Data n) : ℝ := Heat.inserted h a.1 s a.2.1 a.2.2.1 j a.2.2.2

theorem Base.pair (b : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    {k : ℕ} {y : Config 2 (k+k)} {v : Point 2} {w : ℝ} (hy : Function.Injective y)
    (hv : ∀ i, v ≠ y i) (hw : 0 ≤ w) (j j' : Fin 3) (a a' : ℕ → Data (k+k))
    (ha : Tendsto a atTop (near h y v w)) (ha' : Tendsto a' atTop (near h y v w)) :
    ∃ (φ φ' : ℕ → ℕ) (c : ℝ), StrictMono φ ∧ StrictMono φ' ∧
      Tendsto (fun i => value h (ends k) j (a (φ i))) atTop (𝓝 c) ∧
      Tendsto (fun i => value h (ends k) j' (a' (φ' i))) atTop (𝓝 c) := by
  obtain ⟨Δ,e,hd⟩ := b.recovers.detected b.free b.nonzero h.cluster
  have he : 0 < 3 - e := by
    have := (hd.interval b.free hS h.critical).2.2.2
    linarith only [this.trans_le (min_le_right _ _)]
  obtain ⟨g,hg,hctl⟩ := b.doses (v := u) (hv := h.pos) (Q := Q) ⟨h.strict,h.critical⟩
  have hc : 0 < t + w := add_pos_of_pos_of_nonneg ht hw
  obtain ⟨s,hs,hgood⟩ := good_scale hg hc he
    (show (0:ℝ) < 1 + ‖v‖ + ‖y‖ by positivity)
  have hs₀ : 0 < s := (show (0:ℝ) < 1 + ‖v‖ + ‖y‖ by positivity).trans hs
  obtain ⟨φ,N,hN,hφ,hm,hap,hd₀,hd₁,hu⟩ := b.prepare h hd hs₀ ht j ha
  obtain ⟨φ',N',hN',hφ',hm',hap',hd₀',hd₁',hu'⟩ := b.prepare h hd hs₀ ht j' ha'
  let X : Config 2 (k+k) := fun i => s⁻¹ • y i
  let Z : Config 2 1 := fun _ => s⁻¹ • v
  have hsi : s⁻¹ ≠ 0 := (inv_pos.mpr hs₀).ne'
  have hi : Function.Injective (Fin.append Z X) :=
    Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton Z,
      fun i l hil => hy (smul_right_injective _ hsi hil),
      fun _ l hl => hv l (smul_right_injective _ hsi hl)⟩
  have hsmall (x : Point 2) (hx : ‖x‖ ≤ ‖v‖ + ‖y‖) : ‖s⁻¹ • x‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs₀),inv_mul_lt_iff₀ hs₀,mul_one]
    linarith only [hx,hs]
  have hb (i) : ‖Fin.append Z X i‖ < 1 := by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact hsmall v (le_add_of_nonneg_right (norm_nonneg y))
    | right i =>
      rw [Fin.append_right]
      exact hsmall _ ((norm_le_pi_norm y i).trans (le_add_of_nonneg_left (norm_nonneg v)))
  obtain ⟨c,h₁,h₂⟩ := b.row_limit hm hm' hi hb hap hap' (hctl N hN hm) (hctl N' hN' hm')
    hgood hd₀ hd₀' hd₁ hd₁'
  let K := (s^(-Δ))^(k+k) * s^(-e)
  let L := (t+w) * s^(3-e) + 1
  have hrow := eventual_row b.free b.nonzero b.recovers L
  refine ⟨φ,φ',-K*c,hφ,hφ',?_,?_⟩
  · refine (hu.neg.mul h₁).congr' ?_
    filter_upwards [hd₀,hd₁.eventually_le_const (lt_add_one _),
      hm.1.tendsto_atTop.eventually hrow] with i i₁ i₂ i₃
    exact (inserted_scale h b.free _ (hN i) _ _ j _ (i₃ _ ⟨i₁,i₂⟩)).symm
  refine (hu'.neg.mul h₂).congr' ?_
  filter_upwards [hd₀',hd₁'.eventually_le_const (lt_add_one _),
    hm'.1.tendsto_atTop.eventually hrow] with i i₁ i₂ i₃
  exact (inserted_scale h b.free _ (hN' i) _ _ j' _ (i₃ _ ⟨i₁,i₂⟩)).symm

theorem Base.limit (b : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (s : Fin n → Bool) {y : Config 2 n} {v : Point 2} {w : ℝ} (hy : Function.Injective y)
    (hv : ∀ i, v ≠ y i) (hw : 0 ≤ w) :
    ∃ c : ℝ, ∀ j, Tendsto (value h s j) (near h y v w) (𝓝 c) := by
  by_cases hs : Reheat.Reconstruction.Balanced s
  · obtain ⟨k,e,he⟩ := hs.arrange
    have hn : k + k = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    obtain ⟨c,hc⟩ := unify (value h (ends k)) (near h (y ∘ e) v w)
      (b.pair h ht (hy.comp e.injective) (fun i => hv (e i)) hw)
    refine ⟨c,fun j => ?_⟩
    have hm : Tendsto (fun a : Data n => ((a.1,a.2.1 ∘ e,a.2.2) : Data (k+k))) (near h y v w)
        (near h (y ∘ e) v w) := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (near_iff h).mp (tendsto_id (x := near h y v w))
      exact (near_iff h).mpr ⟨h₁,tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp h₂ (e i),h₃,h₄⟩
    refine ((hc j).comp hm).congr fun a => ?_
    simp only [Function.comp_apply,value,Heat.inserted]
    rw [← he,charge_reindex e s a.2.1,hn]
  refine ⟨0,fun j => tendsto_const_nhds.congr' ?_⟩
  obtain ⟨h₁,_,_,h₄⟩ := (near_iff h).mp (tendsto_id (x := near h y v w))
  have h₅ := tendsto_nhdsWithin_iff.mp h₄
  filter_upwards [(h.strict.tendsto_atTop.comp h₁).eventually
    (eventual_row b.free b.nonzero b.recovers (t+(w+1))),h₅.2,
    h₅.1.eventually_le_const (lt_add_one w)] with a ha ha₁ ha₂
  have hr := ha (t + a.2.2.2) ⟨add_nonneg ht.le ha₁,add_le_add_right ha₂ t⟩
  have hz := covariance_unbalanced ⟨hr.pos,hr.le⟩ hs a.2.1 (a.2.2.1,j)
  exact (mul_eq_zero_of_right _ hz).symm

theorem Base.selected (b : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (ht : 0 < t) (n : ℕ) (s : Fin n → Bool) (y : Config 2 n) (v : Point 2) (w : ℝ) : ∃ c : ℝ,
      Function.Injective y → (∀ i, v ≠ y i) → 0 ≤ w →
        ∀ j, Tendsto (value h s j) (near h y v w) (𝓝 c) := by
  by_cases hh : Function.Injective y ∧ (∀ i, v ≠ y i) ∧ 0 ≤ w
  · obtain ⟨c,hc⟩ := b.limit h ht s hh.1 hh.2.1 hh.2.2
    exact ⟨c,fun _ _ _ => hc⟩
  exact ⟨0,fun h₁ h₂ h₃ => (hh ⟨h₁,h₂,h₃⟩).elim⟩

/-- The limit of one inserted bond. -/
def Base.single (b : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (ht : 0 < t) : Heat.SingleBond :=
  fun n s y v w => (b.selected h ht n s y v w).choose

theorem Base.insertion (b : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (ht : 0 < t) : Heat.Insertion h (b.single h ht) := by
  intro n s y v hy hv w hw k x z a hk hx hz ha j
  have hn : Tendsto (fun i => ((k i,x i,z i,a i) : Data n)) atTop (near h y v w) :=
    (near_iff h).mpr ⟨hk,hx,hz,ha⟩
  have hc := (b.selected h ht n s y v w).choose_spec hy hv hw j
  have hd := hc.comp hn
  have he : (fun i => Heat.inserted h (k i) s (x i) (z i) j (a i)) =
      value h s j ∘ fun i => ((k i,x i,z i,a i) : Data n) := rfl
  rw [he]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
