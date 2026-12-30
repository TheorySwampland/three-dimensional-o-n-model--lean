module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The corner combinations of the logarithmic integrals of a finer and
a coarser letter differ by a sum of moved exchange vectors and a
constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Probe
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- Exactly one cell is left in the corner combination of the cells. -/
theorem corner_count (R : ℕ) : ∑ h : Fin 3 → Bool, sign h*((cells (step h) fun _ => (R:ℤ)).card:ℝ) = 1 := by
  let f (b : Bool) : ℝ := (if b then -1 else 1)*((Icc (if b then (1:ℤ) else 0) R).card:ℝ)
  have h₁ (h : Fin 3 → Bool) : sign h*((cells (step h) fun _ => (R:ℤ)).card:ℝ) = ∏ j, f (h j) := by
    rw [sign,cells,Fintype.card_piFinset,Nat.cast_prod,← prod_mul_distrib]
    rfl
  have h₂ := prod_univ_sum (fun _ : Fin 3 => (univ : Finset Bool)) fun _ b => f b
  rw [Fintype.piFinset_univ] at h₂
  rw [sum_congr rfl fun h _ => h₁ h,← h₂]
  refine prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [f]

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L : ℕ}
    {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem flat_local (c : ℝ) : Local 0 fun (_ : Site → A) (_ : Ω) => c :=
  ⟨fun _ => rfl,fun _ => measurable_const,|c|,fun _ _ => le_rfl⟩

theorem vector_const (h : Reported ν p P κ δ) (c : ℝ) :
    h.vector (fun _ _ => c) = c • (Hilbert.tests p).one := by
  have h₁ (n : ℕ) : (Hilbert.sample p h.entries_pos).localize (box n) (h.vector fun _ _ => c) =
      (Hilbert.sample p h.entries_pos).localize (box n) (c • (Hilbert.tests p).one) := by
    rw [h.localize_vector ((flat_local c).mono (Nat.zero_le n))]
    refine Eq.trans ?_ ((Hilbert.sample p h.entries_pos).localize_apply (box n) _).symm
    refine congrArg ((Hilbert.tests p).expand (box n)) (funext fun y => ?_)
    have h₂ := (Hilbert.sample p h.entries_pos).average_one (box n) y
    rw [map_smul,h₂]
    simp [mean]
  exact tendsto_nhds_unique (full_localize h.entries_pos _)
    ((full_localize h.entries_pos (c • (Hilbert.tests p).one)).congr fun n => (h₁ n).symm)

end

variable {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C]

/-- The difference of the private coins of one cell. -/
def coin (F C : Type) [Fintype F] [Fintype C] : ℝ :=
  Real.log (Fintype.card C:ℝ)⁻¹ - Real.log (Fintype.card F:ℝ)⁻¹

/-- The difference of the two corner combinations. -/
def gap {L : ℕ} (P : Sensor F 0 L) (Q : Sensor C 0 L) (R : ℕ) (z : Site → F × C) (σ : Ω) : ℝ :=
  cut Q (Prod.snd ∘ z) 0 (fun _ => (R:ℤ)) σ - cut P (Prod.fst ∘ z) 0 (fun _ => (R:ℤ)) σ

/-- The part of a corner seen from the cell v. -/
def seen (R : ℕ) (v : Site) (h : Fin 3 → Bool) : Finset Site := cells (step h - v) ((fun _ => (R:ℤ)) - v)

theorem move_seen (R : ℕ) (v : Site) (h : Fin 3 → Bool) :
    move v (seen R v h) = cells (step h) fun _ => (R:ℤ) := by
  rw [seen,move_cells,add_sub_cancel,add_sub_cancel]

theorem zero_seen {R : ℕ} {v : Site} {h : Fin 3 → Bool} :
    (0:Site) ∈ seen R v h ↔ v ∈ cells (step h) fun _ => (R:ℤ) := by
  simp only [seen,mem_cells,Pi.sub_apply,Pi.zero_apply]
  exact forall_congr' fun j => ⟨fun h => ⟨by omega,by omega⟩,fun h => ⟨by omega,by omega⟩⟩

theorem gap_sum {L : ℕ} (P : Sensor F 0 L) (Q : Sensor C 0 L) (R : ℕ) (z : Site → F × C) (σ : Ω) :
    gap P Q R z σ = ∑ a ∈ (univ : Finset (Fin 3 → Bool)) ×ˢ cells 0 fun _ => (R:ℤ),
      (if (0:Site) ∈ seen R a.2 a.1 then sign a.1 else 0)*swapAt P Q (move a.2 (seen R a.2 a.1)) a.2 z σ +
        coin F C := by
  have h₁ (h : Fin 3 → Bool) : load Q (Prod.snd ∘ z) (cells (step h) fun _ => (R:ℤ)) σ -
      load P (Prod.fst ∘ z) (cells (step h) fun _ => (R:ℤ)) σ =
        ∑ v ∈ cells (step h) fun _ => (R:ℤ), swapAt P Q (cells (step h) fun _ => (R:ℤ)) v z σ +
          (cells (step h) fun _ => (R:ℤ)).card*coin F C := by
    have e₁ := swap_sum P Q (cells (step h) fun _ => (R:ℤ)) z σ
    rw [load_mix_out (fun _ _ => Set.notMem_empty _),load_mix_in fun _ hi => mem_coe.mpr hi] at e₁
    rw [coin,← e₁]
    ring
  have h₂ (h : Fin 3 → Bool) : ∑ v ∈ cells 0 fun _ => (R:ℤ), (if (0:Site) ∈ seen R v h then sign h else 0)*
      swapAt P Q (move v (seen R v h)) v z σ =
        sign h*∑ v ∈ cells (step h) fun _ => (R:ℤ), swapAt P Q (cells (step h) fun _ => (R:ℤ)) v z σ := by
    have hs : cells (step h) (fun _ => (R:ℤ)) ⊆ cells 0 fun _ => (R:ℤ) := fun v hv => by
      rw [mem_cells] at hv ⊢
      intro j
      have h₃ := hv j
      have h₄ : 0 ≤ step h j := by unfold step; split_ifs <;> norm_num
      exact ⟨h₄.trans h₃.1,h₃.2⟩
    rw [mul_sum,← sum_subset hs fun v _ hv => by rw [ite_eq_right (mt zero_seen.mp hv),zero_mul]]
    exact sum_congr rfl fun v hv => by rw [ite_eq_left (zero_seen.mpr hv),move_seen]
  rw [sum_product,sum_congr rfl fun h _ => h₂ h,gap,cut,cut,corners,corners,← sum_sub_distrib]
  simp only [zero_add,← mul_sub,h₁,mul_add,sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [sum_congr rfl fun h _ => (mul_assoc _ _ _).symm,← sum_mul,corner_count,one_mul]

variable [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters B}
    {P : Sensor F 0 L} {K : F → Law C} {O : Sensor B 0 L} {J : F × C → B → ℝ} {κ δ : ℝ}

/-- The combination of the exchanges at the cell v, seen from v. -/
def front (s : Stair ν p P K O J κ δ) (R : ℕ) (v : Site) : Hilbert p :=
  ∑ h : Fin 3 → Bool, sign h • exch s (seen R v h)

theorem gap_vector (hν : IsFreeBoundaryState betaChi ν) (s : Stair ν p P K O J κ δ) (hh : Homogeneous p) (R : ℕ) :
    s.report.vector (drop (duo P K) O J (R+1+R) (gap P (coarse P K) R)) =
      ∑ v ∈ cells 0 fun _ => (R:ℤ), translate hh v (front s R v) + coin F C • (Hilbert.tests p).one := by
  let I := (univ : Finset (Fin 3 → Bool)) ×ˢ cells 0 fun _ => (R:ℤ)
  let c (a : (Fin 3 → Bool) × Site) : ℝ := if (0:Site) ∈ seen R a.2 a.1 then sign a.1 else 0
  let G (a : (Fin 3 → Bool) × Site) := carry L a.2 (swapAt P (coarse P K) (seen R a.2 a.1) 0)
  have hD : Recovery.Letter.Restart.Repeated L (coarse P K).read := fun σ i =>
    congrArg (fun q : Law F => q.bind K) (s.repeated σ i)
  have hD' : Recovery.Letter.Restart.Repeated L (duo P K).read := fun σ i => Law.ext (funext fun a =>
    congrArg (fun q : Law F => q.mass a.1*(K a.1).mass a.2) (s.repeated σ i))
  have hv (a : (Fin 3 → Bool) × Site) (ha : a ∈ I) : a.2 ∈ box R ∧ seen R a.2 a.1 ⊆ box R := by
    have h₁ := mem_cells.mp (mem_product.mp ha).2
    refine ⟨(box_mem_iff _ _).mpr fun j => ?_,fun u hu => (box_mem_iff _ _).mpr fun j => ?_⟩
    · have := h₁ j
      simp only [Pi.zero_apply] at this
      exact ⟨by omega,by omega⟩
    · have h₂ := h₁ j
      have h₃ := mem_cells.mp hu j
      have h₄ : 0 ≤ step a.1 j := by unfold step; split_ifs <;> norm_num
      simp only [Pi.zero_apply,Pi.sub_apply] at h₂ h₃
      exact ⟨by omega,by omega⟩
  have hc (a) (ha : a ∈ I) : Local (R+1) (swapAt P (coarse P K) (seen R a.2 a.1) 0) :=
    (centered_swap s.report.positive s.report.one s.fine s.rough (hv a ha).2 0).toLocal
  have hG (a) (ha : a ∈ I) : Local (R+1+R) (G a) := (hc a ha).carry (hv a ha).1
  have he : drop (duo P K) O J (R+1+R) (gap P (coarse P K) R) =
      fun w σ => ∑ a ∈ I, c a*drop (duo P K) O J (R+1+R) (G a) w σ + coin F C := by
    funext w σ
    have h₁ (z : Site → F × C) : gap P (coarse P K) R z σ = ∑ a ∈ I, c a*G a z σ + coin F C := by
      rw [gap_sum]
      simp only [swap_carry s.repeated hD]
      rfl
    simp only [drop,h₁,mul_add,sum_add_distrib,mul_sum]
    refine congrArg₂ (· + ·) ?_ (by rw [← sum_mul,odds_words s.under,one_mul])
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
  have hl (a) (ha : a ∈ I) : Local (R+1+R) (drop (duo P K) O J (R+1+R) (G a)) := drop_local s.under (hG a ha)
  rw [he,s.report.vector_add (Local.sum I fun a ha => (hl a ha).const_mul (c a))
    ((flat_local (coin F C)).mono (Nat.zero_le _)),s.report.vector_sum I fun a ha => (hl a ha).const_mul (c a),
    vector_const]
  refine congrArg (· + _) ?_
  have hterm (a) (ha : a ∈ I) : s.report.vector (fun w σ => c a*drop (duo P K) O J (R+1+R) (G a) w σ) =
      sign a.1 • translate hh a.2 (exch s (seen R a.2 a.1)) := by
    rw [s.report.vector_mul (hl a ha)]
    by_cases h₀ : (0:Site) ∈ seen R a.2 a.1
    · rw [exch_eq s h₀ (hv a ha).2 le_rfl,← vector_drop hν s.report hh s.under hD' (hc a ha) (hv a ha).1]
      simp only [c,h₀,ite_true]
      rfl
    · simp only [c,h₀,ite_false,zero_smul,exch,map_zero,smul_zero]
  rw [sum_congr rfl hterm,sum_product_right]
  refine sum_congr rfl fun v _ => ?_
  simp only [front,map_sum,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
