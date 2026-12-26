module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Flux

/-! A neutral group in one sheet factors up to crossings in its
two orientations. A negative surplus in that group already forces
a crossing. No denominator in these comparisons is expanded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v a b : I → ℝ} {S : I → I → Prop} {d : ℕ} {r A B L : ℝ}
    {P N : List (Bool × I)} {X Y : List I}

theorem physical_unit (g : Graph I E) (X Y : List I) :
    physical g 0 (pack X) (pack Y) = residual g 1 (counts X) (counts Y) := by
  simpa only [tags,List.filter_nil,List.map_nil,List.nil_append,counts_nil,zero_add,
    counted_zero,residual_zero,mul_one] using physical_pack g 0 [] [] X Y

private theorem finite_flux (h : Chain.Schedule g |v| 0 a b L 0 S)
    (ha : Access (response g 1) |v| a b S d r A B P N X Y) :
    flux g |v| (counts X) (counts Y) (counted g |v|) (counts (tags true P))
      (counts (tags true N)) (counts (tags false N)) (counts (tags false P)) ≤
      mass g |v| * cost d (3*L) r A B X.length Y.length * Probe.load a b P N := by
  obtain ⟨J,hJ⟩ := exists_screen g |v| 0 (abs_nonneg v) le_rfl
  have hc := h.control hJ
  rw [mul_zero] at hc
  have hf := flux_le hc (ha.room h hJ)
  rw [total_counts,total_counts] at hf
  rw [Chain.load_eq]
  exact hf

theorem finite_neutral (h : Chain.Schedule g |v| 0 a b L 0 S)
    (ha : Access (response g 1) |v| a b S d r A B P N X Y)
    (hb : Access (response g 1) |v| a b S d r A B P N Y X)
    (he : X.length = Y.length) :
    |physical g v (P ++ pack X) (N ++ pack Y) -
      physical g v P N * physical g 0 (pack X) (pack Y)| ≤
      mass g |v| * (2 * cost d (3*L) r A B X.length Y.length) * Probe.load a b P N := by
  rw [physical_pack,physical_counted,physical_unit]
  have hxy : Group.total (counts X) = Group.total (counts Y) := by
    rw [total_counts,total_counts,he]
  refine (neutral g v _ _ _ _ _ _ hxy).trans ((add_le_add (finite_flux h ha)
    (finite_flux h hb)).trans_eq ?_)
  rw [he]
  ring

theorem finite_excess (h : Chain.Schedule g |v| 0 a b L 0 S)
    (ha : Access (response g 1) |v| a b S d r A B P N X Y)
    (he : X.length < Y.length) :
    |physical g v (P ++ pack X) (N ++ pack Y)| ≤
      mass g |v| * cost d (3*L) r A B X.length Y.length * Probe.load a b P N := by
  rw [physical_pack]
  exact (excess g v _ _ _ _ _ _ (by rwa [total_counts,total_counts])).trans (finite_flux h ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
