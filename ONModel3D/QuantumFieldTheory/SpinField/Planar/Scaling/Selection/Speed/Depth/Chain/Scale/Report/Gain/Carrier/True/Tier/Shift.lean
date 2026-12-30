module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Carry
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Tactic.Linarith

/-! The exchange of the letter of a cell and the average over the first
letters commute with common shifts of the letters and of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Block (tile region)
open UniqueCFT.Report (Law)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem load_move {A : Type} [Fintype A] {L : ℕ} {R R' : Sensor A 0 L} {v : Site}
    (h : ∀ i τ, R.read (StatisticalMechanics.shift (Block.center 0 L v) τ) i = R'.read τ (v+i))
    (x : Site → A) (T : Finset Site) (σ : Ω) :
    load R (Reference.shift v x) T (StatisticalMechanics.shift (Block.center 0 L v) σ) =
      load R' x (move v T) σ := by
  let c := Block.center 0 L v
  have hch (τ : Ω) : chance R (Reference.shift v x) T (StatisticalMechanics.shift c τ) =
      chance R' x (move v T) τ := by
    rw [chance,chance,move,prod_map]
    refine prod_congr rfl fun i _ => ?_
    rw [h]
    rfl
  refine congrArg Real.log ?_
  rw [← region_move,total,total,← integral_movePattern (N := 2) c (region 0 L T)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [weight_move,← hch,shift_fill]

private theorem earlier_add (v i : Site) : v+i ∈ earlier v ↔ i ∈ earlier 0 := by
  change toLex v + toLex i < toLex v ↔ toLex i < 0
  exact add_lt_iff_neg_left (toLex v)

private theorem insert_add (v i : Site) : v+i ∈ insert v (earlier v) ↔ i ∈ insert 0 (earlier 0) := by
  rw [Set.mem_insert_iff,Set.mem_insert_iff,earlier_add,add_eq_left]

section
variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {L : ℕ}
    {P : Sensor F 0 L} {Q : Sensor C 0 L}

private theorem mix_move (hP : Repeated L P.read) (hQ : Repeated L Q.read) {S S' : Set Site} {v : Site}
    (h : ∀ i, v+i ∈ S' ↔ i ∈ S) (i : Site) (τ : Ω) :
    (mix P Q S).read (StatisticalMechanics.shift (Block.center 0 L v) τ) i = (mix P Q S').read τ (v+i) := by
  simp only [mix,repeated_read hP,repeated_read hQ,h i]

/-- The exchange at the cell v is the one at the origin, moved by v. -/
theorem swap_carry (hP : Repeated L P.read) (hQ : Repeated L Q.read) (T : Finset Site) (v : Site) :
    swapAt P Q (move v T) v = carry L v (swapAt P Q T 0) := by
  funext z σ
  rw [carry,swapAt,swapAt,load_move (mix_move hP hQ (earlier_add v)) z T σ,
    load_move (mix_move hP hQ (insert_add v)) z T σ]

end

/-- Independent letters outside the image of an injection can be summed out. -/
theorem sum_inj {I J Z : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z] {e : J → I} (he : Injective e)
    (β : I → Z → ℝ) (hβ : ∀ i, ∑ z, β i z = 1) (Φ : (J → Z) → ℝ) :
    ∑ x : I → Z, (∏ i, β i (x i))*Φ (x ∘ e) = ∑ y : J → Z, (∏ j, β (e j) (y j))*Φ y := by
  have hy (y : J → Z) : ∑ x : I → Z with x ∘ e = y, ∏ i, β i (x i) = ∏ j, β (e j) (y j) := by
    let γ (i : I) (z : Z) : ℝ := if ∀ j, e j = i → z = y j then β i z else 0
    have h₁ (x : I → Z) : ∏ i, γ i (x i) = if x ∘ e = y then ∏ i, β i (x i) else 0 := by
      by_cases hx : x ∘ e = y
      · rw [ite_eq_left hx]
        refine prod_congr rfl fun i _ => ite_eq_left ?_
        rintro j rfl
        exact congrFun hx j
      · rw [ite_eq_right hx]
        obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
        exact prod_eq_zero (mem_univ (e j)) (ite_eq_right fun h => hj (h j rfl))
    have h₂ := prod_univ_sum (fun _ : I => (univ : Finset Z)) γ
    rw [Fintype.piFinset_univ] at h₂
    rw [sum_filter,← sum_congr rfl fun x _ => h₁ x,← h₂]
    symm
    refine prod_of_injOn e he.injOn (fun _ _ => mem_coe.mpr (mem_univ _)) (fun i _ hi => ?_) fun j _ => ?_
    · rw [← hβ i]
      exact sum_congr rfl fun z _ => ite_eq_left fun j hj => absurd ⟨j,mem_coe.mpr (mem_univ _),hj⟩ hi
    · rw [sum_eq_single (y j)]
      · exact (ite_eq_left fun j' hj' => by rw [he hj']).symm
      · exact fun z _ hz => ite_eq_right fun h => hz (h j rfl)
      · exact fun h => absurd (mem_univ _) h
  rw [← sum_fiberwise univ (fun x : I → Z => x ∘ e)]
  refine sum_congr rfl fun y _ => ?_
  rw [← hy y,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

variable {Z B : Type} [Fintype Z] [Fintype B] [Nonempty Z] {L n k : ℕ}
    {D : Sensor Z 0 L} {O : Sensor B 0 L} {T : Z → B → ℝ} {H : (Site → Z) → Ω → ℝ}

theorem drop_carry (hu : Under D O T) (hD : Repeated L D.read) (hO : Repeated L O.read) (hH : Local n H)
    {v : Site} (hv : v ∈ box k) :
    drop D O T (n+k) (carry L v H) = carry L v (drop D O T n H) := by
  funext w σ
  have hm (i : Site) (hi : i ∈ box n) : v+i ∈ box (n+k) := by
    rw [Critical.mem_box_norm,Nat.cast_add,add_comm (n:ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hv) (Critical.mem_box_norm.mp hi))
  let e (i : ↥(box n)) : ↥(box (n+k)) := ⟨v+i.val,hm i.val i.property⟩
  have he : Injective e := fun a b h => Subtype.ext (add_left_cancel (congrArg (fun u : ↥(box (n+k)) => u.val) h))
  have hs := sum_inj he (fun i => odds D O T σ i.val (w i.val)) (fun i => odds_total hu σ i.val _)
    fun y : Word Z n => H (extend y) (StatisticalMechanics.shift (Block.center 0 L v) σ)
  rw [carry,drop,drop]
  refine Eq.trans (sum_congr rfl fun x _ => congrArg (_ * ·) ?_) (hs.trans (sum_congr rfl fun y _ =>
    congrArg (· * _) (prod_congr rfl fun i _ => ?_)))
  · refine congrFun (hH.letters fun i hi => ?_) _
    change extend x (v+i) = extend (x ∘ e) i
    simp only [extend,hi,hm i hi,dite_true]
    rfl
  · change odds D O T σ (v+i.val) (w (v+i.val)) (y i) = _
    rw [odds,odds,repeated_read hD,repeated_read hO]
    rfl

theorem vector_drop [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {p : Letters B} {κ δ : ℝ} (h : Reported ν p O κ δ)
    (hh : Homogeneous p) (hu : Under D O T) (hD : Repeated L D.read) (hH : Local n H) {v : Site} (hv : v ∈ box k) :
    h.vector (drop D O T (n+k) (carry L v H)) = translate hh v (h.vector (drop D O T n H)) := by
  rw [drop_carry hu hD h.repeated hH hv]
  exact h.vector_carry hν hh (drop_local hu hH) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
