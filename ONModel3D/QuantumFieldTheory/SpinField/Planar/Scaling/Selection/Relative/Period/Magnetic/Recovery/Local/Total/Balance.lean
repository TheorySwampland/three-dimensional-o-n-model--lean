module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Partition


/-! Compare the one-column background with a complete subdivision. The equality is tested against every exterior, including marked chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total

open Network Network.Flow Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass point)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout place stack)
open Report (vacuum)
open Initial.Place (blank)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v s : ℝ} {n k : ℕ}
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hq : q < 1/2)

variable {a : Spacing} (h : Margin F q v u s a) (i : Fin k) (hu : u < 1/2)


variable {η : Wide} {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (p : Full.Chart η P R) (g : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    {V : Values n (Mass F q)} {O : Family} (ho : Exterior F u O)


open MeasureTheory
variable (l : Dual ℝ (Jet ℂ n))

variable (hf : Fits L v)

def value (η : Wide) (V : Values n (Mass F q)) (Q : Probes n F u) (O : Family)
    (x : Point 2) : ℝ :=
  if hx : x ∈ cube v then (a.val^3)⁻¹ * l (pair (Q O) (h.source η hA hq V ⟨x,hx⟩)) else 0

theorem value_eq (V : Values n (Mass F q)) (Q : Probes n F u) (O : Family)
    (y : cube v) :
    value hA hq h l η V Q O y.val =
      (a.val^3)⁻¹ * l (pair (Q O) (h.source η hA hq V y)) :=
  dite_eq_left y.property

include g in
theorem value_total :
    IntegrableOn (value hA hq h l η V Q O) (cube v) ∧
      l (pair (Q O) (h.total η hA hq V)) =
        ∫ x in cube v, value hA hq h l η V Q O x :=
  window_pair hA hq g O h.blank.window V Fin.elim0 l _ fun y =>
    (value_eq hA hq h l V Q O y).symm

def coreColumn (hs : ∀ i, s ≤ (L.scale i).val) (η : Wide) (V : Values n (Mass F q)) :=
  (h.window L hs).window.column η hA hq V (fun _ => Power.pure 1 (vacuum F q η))

include g in
theorem value_core (hs : ∀ i, s ≤ (L.scale i).val) :
    l (pair (Q O) (coreColumn L hA hq h hs η V)) =
      ∫ x in core v L, value hA hq h l η V Q O x := by
  refine (window_pair hA hq g O (h.window L hs).window V (fun _ => Power.pure 1 (vacuum F q η))
    l _ (fun y => ?_)).2
  rw [core_point η hA hq h V L hs]
  exact (value_eq hA hq h l V Q O (embed L y)).symm

def child (i : Fin k) (η : Wide) (T : Values n (Mass F u)) :=
  fun j => applyOne (single L i) η hA hu (T j)

include h hf p g hr

theorem value_child (hc : Seed.Clearance h.blank.window) (hv : Link.Resolves P η hA hq V)
    (ho : Exterior F u O) :
    l (pair (Q O) (child L hA hu i η (h.total η hA hq V))) =
      ∫ y in cube v, (L.scale i).val^3 *
        value hA hq h l η V Q O (L.center i + (L.scale i).val • y) := by
  let w := fun y : cube v => child L hA hu i η (h.source η hA hq V y)
  have ha (j) : Average (region (cube v)) (child L hA hu i η (h.total η hA hq V) j)
      (fun y => (a.val^3)⁻¹ • w y j) := by
    have ht := carry η hA hu (single L i) (h.blank.window.average η hA hq V Fin.elim0 j)
    have he (M : Mass F u) :
        (single L i).product η hA hu (fun _ => (a.val^3)⁻¹ • M) =
          (a.val^3)⁻¹ • applyOne (single L i) η hA hu M := by
      rw [((single L i).product η hA hu).map_smul_univ
        (fun _ => (a.val^3)⁻¹) (fun _ => M),Fin.prod_univ_one]
      rfl
    simp_rw [he] at ht
    exact ht
  refine (region_pair g O (w := w) measurableSet_ball _ ha l _ (fun y => ?_)).2
  change _ * l (pair _ (fun j => applyOne (single L i) η hA hu (h.source η hA hq V y j))) =
    _ * value hA hq h l η V Q O (move L hf i y).val
  rw [moved L hA hq h i hu hf p g hr ho hc hv,value_eq,map_smul,smul_eq_mul,mul_left_comm]

theorem balance (hs : ∀ i, s ≤ (L.scale i).val)
    (hc : Seed.Clearance h.blank.window) (hv : Link.Resolves P η hA hq V) :
    coreColumn L hA hq h hs η V + (∑ i, child L hA hu i η (h.total η hA hq V)) -
      h.total η hA hq V ∈ kernel Q := by
  refine mem_kernel.mpr fun O ho => (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_
  obtain ⟨hi,he⟩ := value_total hA hq h g (O := O) (V := V) l
  rw [pair_sub,pair_add,Level.pair_sum,map_sub,map_add,map_sum,sub_eq_zero,
    value_core L hA hq h g l hs,he,partition L _ h.outer.le hf hi]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    value_child L hA hq h i hu p g hr l hf hc hv ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end
