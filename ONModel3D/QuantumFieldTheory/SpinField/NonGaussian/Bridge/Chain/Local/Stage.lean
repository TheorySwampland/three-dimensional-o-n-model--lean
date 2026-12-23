module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Both
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.First

/-! The weighted sites of rescaled windows in a free box. One continuous window spreads the site, all legs and marks carry their lattice units, and the family satisfies the assumptions of the site argument along the common limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Qualification (amplitude amplitude_pos)
open Signed (Sequence)
open scoped Topology
variable {P ι : Type} {U : Ultrafilter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)} {M B : ℝ} {L n : ℕ}
  {Λ : Finset Site} {A π : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ}

/-- A box in which the base window and the window of the site have their expected sizes. -/
structure Room (ν : ProbabilityMeasure (SpinConfiguration 2)) (A π : Point 2 → ℝ) (B : ℝ) (n : ℕ) (Λ : Finset Site) :
    Prop where
  pos : 0 < legBox Λ ν n A A
  le : legBox Λ ν n A A ≤ B^2
  sum : ((2:ℝ)^n)^3 ≤ B*∑ x : ↥Λ, π (point n x.val)

/-- The windows which take part in one site argument. -/
structure Windows (A π : Point 2 → ℝ) (a : P → Point 2 → ℝ) (ψ : ℕ → Point 2 → ℝ) (M : ℝ) (L : ℕ) : Prop where
  base : Bump A M L
  site : Bump π M L
  leg : ∀ p, Bump (a p) M L
  mark : ∀ k, Bump (ψ k) M L
  site_le : π ≤ A
  leg_le : ∀ p, a p ≤ A

theorem Room.weight_pos (h : Room ν A π B n Λ) (hB : 0 ≤ B) : 0 < ∑ x : ↥Λ, π (point n x.val) :=
  pos_of_mul_pos_right ((by positivity : (0:ℝ) < ((2:ℝ)^n)^3).trans_le h.sum) hB

/-- The weighted sites of the box. -/
def stage (hν : IsFreeBoundaryState betaChi ν) (hw : Windows A π a ψ M L) (h : Room ν A π B n Λ) : Site.Place P :=
  let _ : Nonempty ↥Λ := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := h.pos
    simp [legBox] at this
  { I := ↥Λ
    E := _
    graph := freeGraph betaChi_pos.le Λ
    w := base Λ ν n A
    leg := fun p => inside Λ (leg ν n (a p))
    mark := fun k => inside Λ (mark ν n (ψ k))
    weight := fun x => π (point n x.val)/∑ y : ↥Λ, π (point n y.val)
    single := fun _ => (Real.sqrt (axial ν (2^n)))⁻¹
    double := fun _ => (amplitude ν (2^n))⁻¹
    ordinary := base_nonneg hν hw.base
    unit := base_unit h.pos
    leg_nonneg := fun p x => leg_nonneg hν (hw.leg p) x.val
    mark_nonneg := fun k x => mark_nonneg hν (hw.mark k) x.val
    weight_nonneg := fun x => div_nonneg (hw.site.nonneg _) (Finset.sum_nonneg fun y _ => hw.site.nonneg _)
    single_nonneg := fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    double_nonneg := fun _ => inv_nonneg.mpr (amplitude_pos hν _).le }

theorem average_scale {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (W : J → I → ℝ) (c : J → ℝ) (S : Finset J)
    (F : (J → I) → ℝ) : Panel.average (fun j => c j • W j) S F = (∏ j ∈ S, c j)*Panel.average W S F := by
  rw [Panel.average,Panel.average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h (j : J) : Panel.weight (fun j => c j • W j) S j (Y j) = (if j ∈ S then c j else 1)*Panel.weight W S j (Y j) := by
    rw [Panel.weight,Panel.weight]
    split_ifs
    · rfl
    · rw [one_mul]
  rw [Finset.prod_congr rfl fun j _ => h j,Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter,mul_assoc]

/-- A bounded rescaling of the marks keeps an admissible sequence. -/
theorem Sequence.rescale {J : Type} [Fintype J] [DecidableEq J] {T T' : ι → Signed.Trial J} (h : Sequence T U)
    {C : ℝ} (hC : 0 ≤ C) (c : ι → J → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hc' : ∀ i j, c i j ≤ C)
    (hh : ∀ᶠ i in U, (T' i).power 2 = (T i).power 2 ∧ (∀ m, (T' i).time 1 m ≤ C^m*(T i).time 1 m) ∧
      ∀ S, (T' i).read S 1 = (∏ j ∈ S, c i j)*(T i).read S 1) : Sequence T' U where
  second := h.second.congr' (hh.mono fun i hi => hi.1.symm)
  time m := by
    obtain ⟨K,hK⟩ := h.time m
    refine ⟨C^m*K,?_⟩
    filter_upwards [hK,hh] with i h₁ h₂
    exact (h₂.2.1 m).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  vacuum S := by
    obtain ⟨K,hK⟩ := h.vacuum S
    refine ⟨C^S.card*max K 0,?_⟩
    filter_upwards [hK,hh] with i h₁ h₂
    rw [h₂.2.2 S]
    refine mul_le_mul ?_ (h₁.trans (le_max_left ..)) (Panel.background_nonneg _ (T i).double _ _) (by positivity)
    exact (Finset.prod_le_prod₀ (fun j _ => hc i j) fun j _ => hc' i j).trans_eq (by rw [Finset.prod_const])

/-- The family of weighted sites satisfies the assumptions of the site argument. -/
theorem stage_regular {v : ι → ℕ} {Λ : ι → Finset Site} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Windows A π a ψ M L) (hB : 0 ≤ B) (hr : ∀ i, Room ν A π B (v i) (Λ i))
    (hs : ∀ k, Sequence (fun i => trial hν hw.base (fun j : Bool => (Bool.rec (hw.mark k) hw.site j :
      Bump (cond j π (ψ k)) M L)) (Λ i) (v i)) U) :
    Site.Regular (fun i => stage hν hw (hr i)) (fun _ => B) (B*B) U where
  mass i := by
    have := (hr i).weight_pos hB
    change ∑ x : ↥(Λ i), π (point (v i) x.val)/∑ y : ↥(Λ i), π (point (v i) y.val) = 1
    rw [← Finset.sum_div,div_self this.ne']
  leg_le i p x := by
    have hs₀ := Real.sqrt_pos.mpr (hr i).pos
    have h₁ : Real.sqrt (legBox (Λ i) ν (v i) A A) ≤ B := by
      rw [← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (hr i).le
    change a p (point (v i) x.val)/legUnit ν (v i) ≤ B*((Real.sqrt (legBox (Λ i) ν (v i) A A))⁻¹*
      (A (point (v i) x.val)/legUnit ν (v i)))
    have h₂ : 1 ≤ B*(Real.sqrt (legBox (Λ i) ν (v i) A A))⁻¹ := by
      rw [← div_eq_mul_inv,one_le_div hs₀]; exact h₁
    have h₃ := div_le_div_of_nonneg_right (hw.leg_le p (point (v i) x.val)) (legUnit_pos hν (v i)).le
    rw [← mul_assoc]
    exact h₃.trans (le_mul_of_one_le_left (div_nonneg (hw.base.nonneg _) (legUnit_pos hν _).le) h₂)
  site_le i x := by
    have hs₀ := Real.sqrt_pos.mpr (hr i).pos
    have h₁ : Real.sqrt (legBox (Λ i) ν (v i) A A) ≤ B := by
      rw [← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (hr i).le
    have hS := (hr i).weight_pos hB
    have hq : (0:ℝ) < Real.sqrt (axial ν (2^(v i))) := Real.sqrt_pos.mpr (Threshold.axial_pos hν _)
    have hp : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
    set S := ∑ y : ↥(Λ i), π (point (v i) y.val)
    change π (point (v i) x.val)/S*(Real.sqrt (axial ν (2^(v i))))⁻¹ ≤ B*B*((Real.sqrt (legBox (Λ i) ν (v i) A A))⁻¹*
      (A (point (v i) x.val)/legUnit ν (v i)))
    have h₂ : 1 ≤ B*(Real.sqrt (legBox (Λ i) ν (v i) A A))⁻¹ := by
      rw [← div_eq_mul_inv,one_le_div hs₀]; exact h₁
    have h₃ : 1/S ≤ B/((2:ℝ)^(v i))^3 := by
      rw [div_le_div_iff₀ hS hp,one_mul]; exact (hr i).sum
    have hA := hw.base.nonneg (point (v i) x.val)
    calc _ = π (point (v i) x.val)*(1/S)*(Real.sqrt (axial ν (2^(v i))))⁻¹ := by ring
      _ ≤ A (point (v i) x.val)*(B/((2:ℝ)^(v i))^3)*(Real.sqrt (axial ν (2^(v i))))⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (hw.site_le _) h₃ (by positivity) hA) (by positivity)
      _ = B*1*(A (point (v i) x.val)/legUnit ν (v i)) := by rw [legUnit]; field_simp
      _ ≤ B*(B*(Real.sqrt (legBox (Λ i) ν (v i) A A))⁻¹)*(A (point (v i) x.val)/legUnit ν (v i)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hB) (div_nonneg hA (legUnit_pos hν _).le)
      _ = _ := by ring
  pair k := by
    have hC : 0 ≤ max B 1 := le_max_of_le_left hB
    refine Sequence.rescale (hs k) hC (fun i j => cond j (((2:ℝ)^(v i))^3/∑ y : ↥(Λ i), π (point (v i) y.val)) 1)
      (fun i j => ?_) (fun i j => ?_) (.of_forall fun i => ?_)
    · have := (hr i).weight_pos hB
      cases j
      · exact zero_le_one
      · exact div_nonneg (by positivity) this.le
    · have := (hr i).weight_pos hB
      cases j
      · exact le_max_right ..
      · refine le_max_of_le_left ?_
        change _/_ ≤ B
        rw [div_le_iff₀ this]
        exact (hr i).sum
    · have hS := (hr i).weight_pos hB
      have he := trial_eq (n := v i) hν hw.base (fun j : Bool => (Bool.rec (hw.mark k) hw.site j :
        Bump (cond j π (ψ k)) M L)) (hr i).pos
      rw [he]
      set S := ∑ y : ↥(Λ i), π (point (v i) y.val)
      set c := ((2:ℝ)^(v i))^3/S
      have hc : c ≤ max B 1 := le_max_of_le_left (by rw [div_le_iff₀ hS]; exact (hr i).sum)
      have hU := markUnit_pos hν (v i)
      let K : ↥(Λ i) → ℝ := (stage hν hw (hr i)).centre
      have hcentre : K = c • inside (Λ i) (mark ν (v i) π) := funext fun x => by
        change π (point (v i) x.val)/S*(amplitude ν (2^(v i)))⁻¹ = c*(π (point (v i) x.val)/markUnit ν (v i))
        have := (amplitude_pos hν (2^(v i))).ne'
        rw [markUnit]
        field_simp
        simp only [c]
        field_simp
      have hπ₀ : 0 ≤ inside (Λ i) (mark ν (v i) π) := fun x => mark_nonneg hν hw.site x.val
      have hψ₀ : 0 ≤ inside (Λ i) (mark ν (v i) (ψ k)) := fun x => mark_nonneg hν (hw.mark k) x.val
      have hK : 0 ≤ K := by rw [hcentre]; exact smul_nonneg (div_nonneg (by positivity) hS.le) hπ₀
      refine ⟨rfl,fun m => ?_,fun T => ?_⟩
      · change Marks.powerTime (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A)
          (K+inside (Λ i) (mark ν (v i) (ψ k))) 1 m ≤ (max B 1)^m*
            Marks.powerTime (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A)
              (inside (Λ i) (mark ν (v i) (∑ j : Bool, cond j π (ψ k)))) 1 m
        have hv : inside (Λ i) (mark ν (v i) (∑ j : Bool, cond j π (ψ k))) =
            inside (Λ i) (mark ν (v i) π)+inside (Λ i) (mark ν (v i) (ψ k)) := funext fun x => by
          change (∑ j : Bool, cond j π (ψ k)) (point (v i) x.val)/_ = π _/_+ψ k _/_
          simp only [Fintype.sum_bool,Pi.add_apply,add_div]
          rfl
        have hb := base_nonneg (Λ := Λ i) (n := v i) hν hw.base
        rw [hv]
        have hV := add_nonneg hπ₀ hψ₀
        refine (time_mono _ hb (add_nonneg hK hψ₀) (V' := (max B 1) •
          (inside (Λ i) (mark ν (v i) π)+inside (Λ i) (mark ν (v i) (ψ k)))) (fun x => ?_) m).trans ?_
        · rw [hcentre]
          have h₁ := mul_le_mul_of_nonneg_right hc (hπ₀ x)
          have h₂ := mul_le_mul_of_nonneg_right (le_max_right B 1) (hψ₀ x)
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          linarith only [h₁,h₂]
        · refine le_of_eq ?_
          simp only [Marks.powerTime]
          rw [← integral_const_mul]
          congr 1
          funext r
          rw [← mul_pow]
          congr 1
          simp only [Marks.dose,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]
      · have hW : (fun j : Bool => if j then K else inside (Λ i) (mark ν (v i) (ψ k))) =
            fun j : Bool => (cond j c 1 : ℝ) • inside (Λ i) (mark ν (v i) (cond j π (ψ k))) := funext fun j => by
          cases j
          · simp only [Bool.false_eq_true,ite_false,Bool.cond_false,one_smul]
          · simpa using hcentre
        change Panel.background (freeGraph betaChi_pos.le (Λ i)) (fun j : Bool => if j then
          K else inside (Λ i) (mark ν (v i) (ψ k))) T 1 = _
        rw [hW,Panel.background,average_scale]
        rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
