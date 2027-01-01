module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.RegionSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place

@[expose] public section
noncomputable section

/-! On a counted magnetic point the padded root is already a
subdiagram. The argument does not require legality of unused rows. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Rooted Hulled root pad slot IsPoint)
open Flow.Room (Below Before)
open Flow.Motor (roots points)

theorem root_below (F : Frame κ) (w : Family) (i : Fin w.1) :
    Below F.ratio.val (Frame.rooted (root w (w.2 i))) w := by
  let v := Flow.sift Flow.Differs (w.2 i) w
  let q : Flow.Sphere := ((w.2 i).center,(w.2 i).scaleOf)
  change Below F.ratio.val (Flow.join v (Flow.Room.seed q)) w
  refine Below.join (fun j => ?_) (fun _ => ?_)
  · exact ⟨Flow.Room.back Flow.Differs (w.2 i) w j,Before.refl _ _⟩
  exact ⟨i,rfl,le_rfl,Item.first_le F.ratio_ge _⟩

variable {r : ℕ} {p : Hulled × Fin r} {n : ℕ}

theorem roots_size (F : Frame κ) (h : points (p,n) ≠ 0) :
    rootHeight F (roots (p,n)).1 ≤ extent F p.1 := by
  have hp : IsPoint p.1.1 n := by
    by_contra hn
    exact h (ite_eq_right hn)
  let i : Fin p.1.1.1 := ⟨n,hp.1⟩
  change rootHeight F (root p.1.1 (slot p.1.1 (Nat.pair i.val 0))) ≤ _
  rw [Flow.Room.slot_eq]
  exact height_mono ((root_below F p.1.1 i).trans (Flow.Room.old_pad p.1.1 p.1.2 _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A normalized average needs a price comparison only on
the support of the original unnormalized kernel. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {μ : Measure Q} [SFinite μ] {a : P × Q → ℝ} {b : P → ℝ} {g : P × Q → ℝ}
    {S : F.Quantity o (P × Q)} {C K : ℝ}

def Timed.average_on (h : Timed F τ a S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    {c : Flow.Weight P} (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) {A : P → ℝ} (hA : Measurable A) (hp : ∀ p, 0 < A p)
    (hK : 0 ≤ K) (ha : Measurable a) (hb : Measurable b) (h₀ : ∀ p, 0 < b p)
    (hC : 0 ≤ C) (he : ∀ p y, g (p,y) ≠ 0 → |a (p,y)| ≤ C * b p) :
    Timed F τ b (Symbol.average μ S c hc hg hA hp hK) := by
  refine h.average hτ hc hg hA hp hK ?_
  refine price_of_bound (Flow.measurable_fairKernel hg hA) ha hb h₀ hK
    (Flow.fairKernel_integrable hg) (Flow.fairKernel_bound hg hK hp)
    hC fun p y hn => he p y ?_
  intro hzero
  apply hn
  simp [Flow.fairKernel,hzero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The counting kernel of the motor retains only the genuine
roots of the diagram. All three contributions use the same hull. -/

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

open Flow.Motor (measurable_points roots measurable_roots heavy)

set_option maxHeartbeats 1200000 in
def Located.touches (h : Located δ M) :
    Timed F (discount F δ) (tax δ (extent F)) M.touches := by
  have hv := (h.touch.pull roots measurable_roots).scale
    ((F.hulledRow r).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const
  refine hv.average_on h.margin.unit rfl measurable_points
    ((Flow.measurable_size F.ratio.val).comp (measurable_fst.comp measurable_fst))
    (fun p => Flow.size_pos _ p.1.1) zero_le_one
    ((measurable_tax (measurable_rootHeight F)).comp measurable_roots)
    (measurable_tax (measurable_extent F)) (fun _ => Real.exp_pos _) zero_le_one ?_
  intro p n hn
  change |Real.exp (δ * rootHeight F (roots (p,n)).1)| ≤ 1 * Real.exp (δ * extent F p.1)
  rw [abs_of_pos (Real.exp_pos _),one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (roots_size F hn) h.margin.pos.le)

def Located.raw (h : Located δ M) :
    Timed F (discount F δ) (tax δ (extent F)) M.raw := by
  refine Timed.added (fun i : Fin 3 => ?_)
  match i with
  | 0 => exact (h.margin.bulk (M := M) h.cell).scale (heavy F r) (fun _ => 1) measurable_const
  | 1 => exact h.touches.scale (heavy F r) (fun _ => 1) measurable_const
  | 2 => exact h.away.scale (heavy F r) (fun _ => 1) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
