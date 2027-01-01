module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Density
import Mathlib.Tactic.FieldSimp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Motor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.RegionSum

@[expose] public section
noncomputable section

/-! Change only the external price of an analytic family of scalar
rows. A finite set of output positions needs no variable price. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {a b : P → ℝ} {S Y : F.Quantity o P}

def Timed.reprice (h : Timed F τ a S) (ha : Measurable a) (hb : Measurable b)
    (hp : ∀ p, 0 < b p) {C : ℝ} (hC : 0 ≤ C) (h₁ : ∀ p, |a p| ≤ C * b p) :
    Timed F τ b S := by
  have hd : ∀ p, |a p / b p| ≤ C := fun p => by
    rw [abs_div,abs_of_pos (hp p),div_le_iff₀ (hp p)]
    exact h₁ p
  let L := Flow.pullback (id : Wide × (ℤ × P) → _) measurable_id
    (fun p => a p.2.2 / b p.2.2)
    ((ha.div hb).comp (measurable_snd.comp measurable_snd)) hC (fun p => hd p.2.2)
  refine ⟨fun T => L (h.map T),(L.analyticAt _).comp h.analytic,?_⟩
  intro T u p
  refine (h.sum T u p).congr_fun fun n => ?_
  change τ^n.natAbs * b p * (a p / b p * h.map T (u,n,p)) = _
  have := hp p
  field_simp

abbrev Flat (τ : ℝ) (S : F.Quantity o P) := Timed F τ (fun _ => 1) S

def Timed.finite [Fintype P] [DiscreteMeasurableSpace P] (h : Timed F τ a S) : Flat τ S :=
  h.reprice .of_discrete measurable_const (fun _ => one_pos)
    (Finset.sum_nonneg (s := Finset.univ) (f := fun i => |a i|) fun _ _ => abs_nonneg _)
    fun p => by
      rw [mul_one]
      exact Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)

def Timed.left_mul (h : Timed F τ a S) (Y : F.Quantity o P) :
    Timed F τ a (Y.mul S) where
  map T := Flow.times (repeatAt P (Y.map T)) (h.map T)
  analytic := Flow.analytic_apply (((Flow.times (P := Wide × (ℤ × P))).analyticAt _).comp
    (((repeatAt P).analyticAt _).comp Y.analytic)) h.analytic
  sum T u p := by
    refine ((h.sum T u p).mul_left (Y.map T (u,p))).congr_fun fun n => ?_
    change τ^n.natAbs * a p * (repeatAt P (Y.map T) (u,n,p) * h.map T (u,n,p)) = _
    rw [repeat_apply,mul_left_comm]

def Timed.left_weigh (h : Timed F τ a S) (Y : F.Quantity o P)
    (hS : S.weight = Flow.Weight.one) : Timed F τ a (Y.weigh S hS) :=
  ⟨(h.left_mul Y).map,(h.left_mul Y).analytic,(h.left_mul Y).sum⟩

def Timed.left_times (h : Timed F τ a S) (Y : F.Quantity o P)
    (hY : Y.weight = Flow.Weight.one) (hS : S.weight = Flow.Weight.one) :
    Timed F τ a (Y.times S hY hS) :=
  ⟨(h.left_mul Y).map,(h.left_mul Y).analytic,(h.left_mul Y).sum⟩

def Timed.times (h : Timed F τ a S) (Y : F.Quantity o P)
    (hS : S.weight = Flow.Weight.one) (hY : Y.weight = Flow.Weight.one) :
    Timed F τ a (S.times Y hS hY) :=
  ⟨(h.mul Y).map,(h.mul Y).analytic,(h.mul Y).sum⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Shift the actual integer phases when a unit computation is
transported to a sphere. This is an isometry on the summation index.
The change of weight has norm at most one after charging the shift. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {a b : P → ℝ} {S Y : F.Quantity o P}

def multiplier (τ : ℝ) (m n : ℤ) : ℝ := τ^(n-m).natAbs * τ^m.natAbs / τ^n.natAbs

theorem multiplier_bound (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (m n : ℤ) :
    |multiplier τ m n| ≤ 1 := by
  have hi : n.natAbs ≤ (n-m).natAbs + m.natAbs := by
    simpa only [sub_add_cancel] using Int.natAbs_add_le (n-m) m
  unfold multiplier
  have hv := hτ.1
  rw [abs_of_pos (div_pos (mul_pos (pow_pos hv _) (pow_pos hv _)) (pow_pos hv _)),
    div_le_one (pow_pos hv _),← pow_add]
  exact pow_le_pow_of_le_one hv.le hτ.2.le hi

def moved (e : P → ℤ) (p : Wide × (ℤ × P)) := (p.1,p.2.1-e p.2.2,p.2.2)

variable {e : P → ℤ}

theorem measurable_moved (he : Measurable e) : Measurable (moved e) :=
  measurable_fst.prodMk (((measurable_fst.comp measurable_snd).sub
    (he.comp (measurable_snd.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))

def shuttle (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (he : Measurable e) : Slots P →L[ℝ] Slots P :=
  Flow.pullback (moved e) (measurable_moved he)
    (fun p => multiplier τ (e p.2.2) p.2.1)
    ((measurable_of_countable (fun x : ℤ × ℤ => multiplier τ x.1 x.2)).comp
      ((he.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)))
    zero_le_one fun _ => multiplier_bound hτ _ _

def Timed.shift (h : Timed F τ a S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (he : Measurable e) :
    Timed F τ (fun p => a p * cost τ e p) S where
  map T := shuttle hτ he (h.map T)
  analytic := ((shuttle hτ he).analyticAt _).comp h.analytic
  sum T u p := by
    refine ((Equiv.subRight (e p)).hasSum_iff.mpr (h.sum T u p)).congr_fun fun n => ?_
    change τ^n.natAbs * (a p * (τ^(e p).natAbs)⁻¹) *
      (multiplier τ (e p) n * h.map T (u,n-e p,p)) =
      τ^(n-e p).natAbs * a p * h.map T (u,n-e p,p)
    have := hτ.1
    unfold multiplier
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The boundary systems act on the unshifted columns without
changing the integer index of an insertion. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Weight Tuning)

variable {ι ρ ν : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Countable ν] [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [Countable ρ]
    [MeasurableSpace ν] [DiscreteMeasurableSpace ν] {X : F.Quantity o (ι × ν)}

def Flat.act (h : Flat τ X) (M : F.Quantity o (ρ × ι)) (hM : M.weight = Weight.one)
    (hx : X.weight = Weight.one) : Flat τ (F.act M hM X hx) := by
  refine Timed.added (fun i : ι => ?_)
  exact (h.pull (fun q : ρ × ν => (i,q.2)) .of_discrete).left_times
    (M.pull (fun q : ρ × ν => (q.1,i)) .of_discrete) (Symbol.pull_one hM _ _) (Symbol.pull_one hx _ _)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {Y : F.Quantity o (κ × ν)}

def Flat.charge (h : Flat τ Y) (hY : Y.weight = Weight.one) :
    Flat τ (F.charge Y hY) := by
  refine Timed.added (fun i : κ => ?_)
  exact (h.pull (fun q : Fin F.ends.count × ν => (i,q.2)) .of_discrete).times
    (Symbol.constant (fun q => F.ends.right i q.1) .of_discrete
      (K := ∑ w, ‖F.ends.right i w‖) fun q =>
        Finset.single_le_sum (f := fun w => ‖F.ends.right i w‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ q.1)) (Symbol.pull_one hY _ _) rfl

def Flat.respond {K : F.Quantity o ((κ ⊕ Fin 2) × (κ ⊕ Fin 2))}
    {X : F.Quantity o (κ × (Fin 2 × Fin r))}
    (h : Flat τ X) (hK : K.weight = Weight.one) (hx : X.weight = Weight.one) :
    Flat τ (F.respond K hK X hx) :=
  h.act (K.pull (fun q : (κ ⊕ Fin 2) × κ => (q.1,.inl q.2)) .of_discrete)
    (Symbol.pull_one hK _ _) hx

def Flat.reply {K : F.Quantity o ((κ ⊕ Fin 1) × (κ ⊕ Fin 1))}
    {D : F.Quantity o (κ × κ)} {X : F.Quantity o (Fin F.ends.count × Fin r)}
    (h : Flat τ X) (hD : D.weight = Weight.one) (hK : K.weight = Weight.one)
    (hx : X.weight = Weight.one) : Flat τ (F.reply D hD K hK X hx) := by
  have h₁ := h.act (F.fixedTable o fun q : κ × Fin F.ends.count => F.ends.right q.1 q.2) rfl hx
  have h₂ := h₁.act (D.pull Prod.swap .of_discrete) (Symbol.pull_one hD _ _) rfl
  have h₃ := h₂.act (K.pull (fun q : κ × κ => (.inl q.2,.inl q.1)) .of_discrete)
    (Symbol.pull_one hK _ _) rfl
  exact h₃.act (F.fixedTable o fun q : Fin F.ends.count × κ => F.ends.left q.2 q.1) rfl rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Both right hand sides of the boundary systems are read from
the same decomposed density, at their actual fixed unit spheres. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

open Network.Flow (Motor Weight)
open Frame (Place)
variable {δ : ℝ} {r : ℕ} {E : F.Quantity o (Place r)}
    {b : Q → ℝ} {σ : Q × ℕ → Family} {U : Set ((Q × ℕ) × Point 2)}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

def Margin.source (h : Margin F δ) (N : Tuning κ) (h₀ : Placed (discount F δ) E)
    (hE : E.weight = F.placed r) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    Flat (discount F δ) (F.source N E hE G hG) := by
  have hh := h.halo N h₀ hE G hG
  unfold Frame.source Frame.probe
  refine Timed.added (fun i : Fin F.ends.count => ?_)
  have hl := (hh.pull (fun q : κ × (Fin 2 × Fin r) => (F.sample N i q.2.1,q.2.2)) .of_discrete).finite
  exact hl.scale Weight.one (fun q => F.ends.left q.1 i) .of_discrete

def Margin.tail (h : Margin F δ) (N : Tuning κ) (h₀ : Placed (discount F δ) E)
    (hE : E.weight = F.placed r) : Flat (discount F δ) (F.tail N E hE) := by
  refine Timed.added (fun i : Fin F.ends.count => ?_)
  have he := h.exterior N h₀ hE (F.flat o) rfl (F.measurable_core' i)
    measurable_id 1 Weight.one (measurable_templateCost F i) (fun _ _ hy => template_radius i hy)
  have hl := (he.pull (fun q : Fin F.ends.count × Fin r => (Frame.unit,q.2)) .of_discrete).finite
  exact hl.scale Weight.one (fun q => if q.1 = i then 1 else 0) .of_discrete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
