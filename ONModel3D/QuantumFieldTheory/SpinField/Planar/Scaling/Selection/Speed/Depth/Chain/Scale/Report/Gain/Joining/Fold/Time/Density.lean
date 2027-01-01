module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build

@[expose] public section
noncomputable section

/-! The mask in a change of weight is fixed before the periods
are split. Each period undergoes the same bounded multiplication. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {S : F.Quantity o P} {a : P → ℝ}

def atSlot (f : Q → P) (p : Wide × (ℤ × Q)) := (p.1,p.2.1,f p.2.2)

def omitTime (p : Wide × (ℤ × P)) := (p.1,p.2.2)

theorem measurable_atSlot {f : Q → P} (hf : Measurable f) : Measurable (atSlot f) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hf.comp (measurable_snd.comp measurable_snd)))

theorem measurable_omitTime : Measurable (omitTime (P := P)) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

def Timed.pull (h : Timed F τ a S) (f : Q → P) (hf : Measurable f) :
    Timed F τ (a ∘ f) (S.pull f hf) :=
  let L := Flow.pullback (atSlot f) (measurable_atSlot hf) (fun _ => 1) measurable_const zero_le_one
    fun _ => (abs_one (α := ℝ)).le
  { map := fun T => L (h.map T)
    analytic := (L.analyticAt _).comp h.analytic
    sum := fun T u p => by
      change HasSum (fun n : ℤ => τ^n.natAbs * a (f p) * (1 * h.map T (u,n,f p)))
        (1 * S.map T (u,f p))
      simp only [one_mul]
      exact h.sum _ _ _ }

def Timed.multiply (h : Timed F τ a S) (Y : F.Quantity o P)
    (m : Wide × P → ℝ) (hm : Measurable m) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ p, |m p| ≤ K) (he : ∀ T p, Y.map T p = m p * S.map T p) :
    Timed F τ a Y :=
  let L := Flow.pullback (id : Wide × (ℤ × P) → _) measurable_id (m ∘ omitTime)
    (hm.comp measurable_omitTime) hK fun p => hb (omitTime p)
  { map := fun T => L (h.map T)
    analytic := (L.analyticAt _).comp h.analytic
    sum := fun T u p => by
      rw [he]
      refine ((h.sum T u p).mul_left _).congr_fun fun n => ?_
      exact mul_left_comm _ _ _ }

def Timed.rescale (h : Timed F τ a S) (c : Flow.Weight P) (m : P → ℝ) (hm : Measurable m) :
    ∀ {K : ℝ} (hK : 0 ≤ K), Timed F τ a (S.rescale c m hm hK) := fun {K} hK =>
  h.multiply _ (fun p => Flow.Weight.trim S.weight c m K p.2 *
      (S.weight.level p.1 p.2 / c.level p.1 p.2))
    (((Flow.Weight.measurable_trim S.weight c hm K).comp measurable_snd).mul
      (S.weight.measurable_level.div c.measurable_level)) hK
    (fun p => Flow.Weight.trim_level S.weight c m hK p.1 p.2) (fun _ _ => rfl)

def Timed.scale (h : Timed F τ a S) (c : Flow.Weight P) (m : P → ℝ) (hm : Measurable m) :
    Timed F τ a (F.scale S c m hm) :=
  h.rescale c m hm F.bound_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The unmarked factor of a product has the same value at every
phase. Finite addition uses a single choice of base point. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {S Y : F.Quantity o P} {a : P → ℝ}

def repeatAt (P : Type*) [MeasurableSpace P] :
    Table.Map (Wide × P) →L[ℝ] Slots P :=
  Flow.pullback omitTime measurable_omitTime (fun _ => 1) measurable_const zero_le_one fun _ =>
    (abs_one (α := ℝ)).le

theorem repeat_apply (x : Table.Map (Wide × P)) (u : Wide) (n : ℤ) (p : P) :
    repeatAt P x (u,n,p) = x (u,p) := one_mul _

def Timed.mul (h : Timed F τ a S) (Y : F.Quantity o P) :
    Timed F τ a (S.mul Y) where
  map T := Flow.times (h.map T) (repeatAt P (Y.map T))
  analytic := Flow.analytic_apply (((Flow.times (P := Wide × (ℤ × P))).analyticAt _).comp h.analytic)
    (((repeatAt P).analyticAt _).comp Y.analytic)
  sum T u p := by
    refine ((h.sum T u p).mul_right (Y.map T (u,p))).congr_fun fun n => ?_
    change τ^n.natAbs * a p * (h.map T (u,n,p) * repeatAt P (Y.map T) (u,n,p)) = _
    rw [repeat_apply,← mul_assoc]

def Timed.weigh (h : Timed F τ a S) (Y : F.Quantity o P) (hY : Y.weight = Flow.Weight.one) :
    Timed F τ a (S.weigh Y hY) :=
  ⟨(h.mul Y).map,(h.mul Y).analytic,(h.mul Y).sum⟩

def Timed.added {I : Type*} [Fintype I] {S : I → F.Quantity o P} {c : Flow.Weight P}
    {hc : ∀ i, (S i).weight = c} (h : ∀ i, Timed F τ a (S i)) :
    Timed F τ a (Symbol.sum S c hc) where
  map T := ∑ i, (h i).map T
  analytic := Finset.analyticAt_fun_sum _ fun i _ => (h i).analytic
  sum T u p := by
    have he : (Symbol.sum S c hc).map T (u,p) = ∑ i, (S i).map T (u,p) :=
      map_sum (Table.eval (u,p)) _ _
    rw [he]
    refine (hasSum_sum (s := Finset.univ) fun i _ => (h i).sum T u p).congr_fun fun n => ?_
    rw [← Table.eval_apply,map_sum,Finset.mul_sum]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Opening a marked sphere and refining a touching point change
the diagram. Neither operation moves the new insertion sphere. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Frame (Place)
variable {r : ℕ} {E E₀ : F.Quantity o (Place r)}
    {K : F.Quantity o (Fin F.ends.count × Fin F.ends.count)}

abbrev Placed (τ : ℝ) (S : F.Quantity o (Place r)) :=
  Timed F τ (cost τ (phase F)) S

def opening (h₀ : Placed τ E₀) (h : Placed τ E) (hK : K.weight = Flow.Weight.one) :
    ∀ q, Placed τ (F.openTerm E₀ E K hK q)
  | none => h₀.scale _ _ _
  | some none => (h.pull F.dropped F.measurable_dropped).scale _ _ _
  | some (some (q,k)) =>
    (((h.pull (fun p : Place r => (F.closed (cond k q.1 q.2) k p,p.2))
      ((F.measurable_closed _ k).prodMk measurable_snd)).mul
        (F.read o (F.closed (cond k q.2 q.1) !k) (F.measurable_closed _ _))).weigh
      (K.pull (fun _ => q) measurable_const) (Symbol.pull_one hK _ _)).scale _ _ _

def opened (h : Placed τ E) (hK : K.weight = Flow.Weight.one) :
    ∀ n, Placed τ (F.opened E K hK n)
  | 0 => h
  | n+1 => Timed.added (opening h (opened h hK n) hK)

def refined (h : Placed τ E) (m : ℕ) (θ : ℝ)
    (S : F.Quantity o ℕ) (hS : S.weight = Flow.Weight.one) :
    Placed τ (F.refined m θ E S hS) := by
  unfold Frame.refined
  refine Timed.added ?_
  intro k
  cases k
  · exact ((h.pull (F.yielded m) (F.measurable_yielded m)).weigh
      (S.pull (fun p => F.touched p - 1) ((measurable_from_nat (f := fun n => n-1)).comp
        F.measurable_touched)) (Symbol.pull_one hS _ _)).scale _ _ _
  · exact h.scale _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The actual density, including its local refinements and
subtractions, is represented by one analytic table of periods. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {N : Flow.Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hk : (1/2:ℝ) ≤ τ^F.long)

def density : Placed τ s.density :=
  refined (opened (insertion (F.charge s.column rfl) rfl hτ hk)
      (K := F.clamp s.twin rfl) rfl N.depth)
    N.finer (F.finer N.finer).val (F.climb s.steady N.finer s.fine s.fine') rfl

omit [Nonempty κ] in
theorem density_sum :
    ∀ᶠ T in 𝓝 o, ∀ (u : Wide) (p : Frame.Place r),
    HasSum (fun n : ℤ => τ ^ n.natAbs * cost τ (phase F) p *
      (density s hτ hk).map T (u,n,p) * (F.placed r).level u p)
      (s.density.form (Flow.value F.cost F.period_pos T u.width) p) := by
  filter_upwards [s.density.eval] with T hT u p
  rw [← hT u p]
  exact ((density s hτ hk).sum T u p).mul_right _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
