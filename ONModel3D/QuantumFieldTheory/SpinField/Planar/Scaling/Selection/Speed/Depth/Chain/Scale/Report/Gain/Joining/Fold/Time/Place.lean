module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Density
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-! All three appearances of the density in the solved response
are computed from one choice of phase rows. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Motor Tuning Family)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {N : Tuning κ} {r : ℕ} {δ : ℝ}

structure Located (δ : ℝ) (M : Motor F N r o) where
  margin : Margin F δ
  cell : Placed (discount F δ) M.density
  close : Flat (discount F δ) M.near
  remote : Flat (discount F δ) M.far

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Nonempty κ] {V : Family → ℝ}

set_option maxHeartbeats 1200000 in
def Margin.located (h : Margin F δ) (s : F.Solvable ι N r o V) : Located δ s.motor := by
  let t := density s h.unit h.arm
  let X := h.source N t rfl (F.geometric s.climb rfl) rfl
  let Y := h.tail N t rfl
  exact ⟨h,t,X.respond (K := Symbol.bordered (F.propagator s.ladder rfl s.climb rfl)
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl s.steady N.normal s.point) rfl rfl,
    Y.reply (D := s.twin) (K := Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
      (F.hollowed o) rfl rfl s.steady (fun _ => N.vacuum) s.empty) rfl rfl rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The integer part of the actual scale is retained even on the
branches that are computed once at the unit sphere. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Sphere)
open Real (log exp)
variable {δ : ℝ} {R : P → ℝ} {q : P → Sphere} {S : F.Quantity o P}

def Flat.onSphere (h : Flat (discount F δ) S) (hd : Margin F δ) (hq : Measurable q)
    (hR : Measurable R) (hf : ∀ p, Fits (R p) (q p)) :
    Timed F (discount F δ) (fun p => exp (δ * R p)) S := by
  let e : P → ℤ := fun p => F.octave (q p).2.val
  have he : Measurable e :=
    F.measurable_octave.comp (measurable_subtypeVal.comp (measurable_snd.comp hq))
  have hv : Measurable (cost (discount F δ) e) :=
    (measurable_of_countable (fun n : ℤ => (discount F δ ^ n.natAbs)⁻¹)).comp he
  refine (h.shift hd.unit he).reprice (measurable_const.mul hv)
    (Real.measurable_exp.comp (measurable_const.mul hR)) (fun _ => Real.exp_pos _)
    (Real.exp_pos (δ * log F.period)).le (fun p => ?_)
  have hl := hd.at_shell 0 0 (x := (q p).2.val) (C := 0) (R := R p) (by
    simpa only [Fits,zero_add,Nat.cast_zero,zero_mul,add_zero] using hf p)
  rw [one_mul,cost,abs_of_pos (inv_pos.mpr (pow_pos hd.unit.1 _))]
  simpa only [Nat.cast_zero,sub_zero,zero_add,one_mul,pow_zero,mul_one] using hl

open Network.Flow (Hulled Rooted)

variable {r : ℕ}

def Flat.hull {S : F.Quantity o (Hulled × Fin r)}
    (h : Flat (discount F δ) S) (hd : Margin F δ) :
    Timed F (discount F δ) (tax δ (extent F)) S :=
  Flat.onSphere (P := Hulled × Fin r) (q := fun p : Hulled × Fin r => p.1.2)
    (R := fun p : Hulled × Fin r => extent F p.1) h hd
    (measurable_snd.comp measurable_fst)
    ((measurable_extent F).comp measurable_fst) (fun p => fits_pad F p.1.1 p.1.2)

def Flat.atRoot {S : F.Quantity o (Rooted × Fin r)}
    (h : Flat (discount F δ) S) (hd : Margin F δ) :
    Timed F (discount F δ) (tax δ (rootHeight F)) S :=
  Flat.onSphere (P := Rooted × Fin r) (q := fun p : Rooted × Fin r => p.1.2.1)
    (R := fun p : Rooted × Fin r => rootHeight F p.1) h hd
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
    ((measurable_rootHeight F).comp measurable_fst) (fun p => fits_pad F p.1.1 p.1.2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The first term keeps the phase of the newly inserted point.
The two terms on the unit reference point start at the actual root. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Rooted Hulled Weight Motor Tuning Sphere)
open QFTInfra.Foundation (Point radius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {δ : ℝ} {N : Tuning κ} {M : Motor F N r o}

set_option maxHeartbeats 1400000 in
def Located.touch (h : Located δ M) :
    Timed F (discount F δ) (tax δ (rootHeight F)) M.touch := by
  refine Timed.weigh ?_ (M.soft.pull (fun _ => ()) measurable_const)
    (Symbol.pull_one M.soft_weight _ _)
  refine Timed.added ?_
  rintro (_ | c | i)
  · exact (h.margin.halo N h.cell M.density_weight M.zeroth M.zeroth_weight).scale
      (F.rest r) (fun _ => 1) measurable_const
  · have hm := h.close.pull (fun p : Rooted × Fin r => (.inr c,(p.1.2.2,p.2)))
      (measurable_const.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    let S := (F.husks N M.zeroth M.zeroth_weight).pull
      (fun p : Rooted × Fin r => (p.1.1,(p.1.2.1,c)))
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_const))
    exact ((Flat.atRoot hm h.margin).left_weigh S (Symbol.pull_one M.near_weight _ _)).scale
      (F.rest r) (fun _ => -1) measurable_const
  · have ht := h.close.pull (fun q : κ × (Fin 2 × Fin r) => (.inl q.1,q.2)) .of_discrete
    have he := (Flat.act ht M.dual M.dual_weight (Symbol.pull_one M.near_weight _ _)).charge rfl
    have hm := he.pull (fun p : Rooted × Fin r => (i,(p.1.2.2,p.2)))
      (measurable_const.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    exact ((Flat.atRoot hm h.margin).left_weigh
      ((F.stems N i M.first M.first_weight).pull Prod.fst measurable_fst) rfl).scale
        (F.rest r) (fun _ => 1) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Both vacuum and full exterior integrals retain their moving
insertion. The finite boundary column uses the enclosing sphere. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Rooted Hulled Weight Motor Tuning Sphere)
open QFTInfra.Foundation (Point radius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {δ : ℝ} {N : Tuning κ} {M : Motor F N r o}

set_option maxHeartbeats 1400000 in
def Located.away (h : Located δ M) :
    Timed F (discount F δ) (tax δ (extent F)) M.away := by
  unfold Motor.away Frame.distant
  refine Timed.added ?_
  rintro (_ | _ | i)
  · have he := h.margin.exterior N h.cell M.density_weight (F.flat o) rfl
      Frame.measurable_wrap measurable_snd 0 F.hulled (measurable_extent F)
      (fun _ _ hy => wrap_radius hy)
    exact he.scale (F.hulledRow r) (fun _ => 1) measurable_const
  · have he := h.margin.exterior N h.cell M.density_weight (F.flat o) rfl
      Frame.measurable_shellsOnly measurable_snd 0 Weight.one (measurable_extent F)
      (fun _ _ hy => ring_radius hy)
    exact (he.left_weigh ((F.read o Prod.fst measurable_fst).pull
      (Prod.fst : Hulled × Fin r → Hulled) measurable_fst) rfl).scale
        (F.hulledRow r) (fun _ => -1) measurable_const
  · have he := h.remote.pull (fun p : Hulled × Fin r => (i,p.2))
      (measurable_const.prodMk measurable_snd)
    exact ((Flat.hull he h.margin).left_weigh
      ((F.swing o i).pull (Prod.fst : Hulled × Fin r → Hulled) measurable_fst)
      (Symbol.pull_one M.far_weight _ _)).scale (F.hulledRow r) (fun _ => 1) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
