module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Polynomial

/-! Read a local graph directly on the magnetic sheet. The
observation of a finite product is polynomial in this functional
and the local alphabet vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Network Network.Flow
open Flow.Slot (Mass Local price point)
variable {κ A : Type} {F : Frame κ} {u : ℝ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

variable (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (o : F.Tables)

def reader : Flow.Site F.ratio.val F.cost 1 (Local F u) where
  width _ := η.width
  family := Subtype.val
  factor w := (price F η.val w.val)⁻¹
  width_measurable := measurable_const
  family_measurable := measurable_subtypeVal
  factor_measurable := ((Flow.Slot.measurable_price _ _).comp measurable_subtypeVal).inv
  nonneg := zero_le_one
  positive _ := η.nonneg
  pays w := by
    have hp := Flow.Slot.price_pos F η.val w.val
    rw [abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact w.property.load_le hA hu η.nonneg

def read (x : X) : W →L[ℝ] ℝ :=
  (N.eval (Local F u)).flip ((reader hA hu η).read F.ratio.property F.cost_pos F.period_pos
    (F.put o η.width x))

theorem analytic (x : X) : AnalyticAt ℝ (read hA hu η o) x := by
  have he : AnalyticAt ℝ (N.eval (Local F u)).flip
      ((reader hA hu η).read F.ratio.property F.cost_pos F.period_pos (F.put o η.width x)) :=
    ContinuousLinearMap.analyticAt _ _
  exact he.comp_of_eq (((reader hA hu η).read_analytic _ _ _ _).comp_of_eq
    (Flow.Slot.put_analytic o η x) rfl) rfl

theorem read_point (x : X) (w : Local F u) :
    read hA hu η o x (point η w) =
      value F.cost F.period_pos (F.put o η.width x) η.width w.val := by
  change N.eval (Local F u) (point η w) ((reader hA hu η).read F.ratio.property F.cost_pos
    F.period_pos (F.put o η.width x)) = _
  rw [point,map_smul,_root_.smul_apply,N.eval_dirac,Flow.Site.read_apply]
  exact mul_inv_cancel_left₀ (Flow.Slot.price_pos _ _ _).ne' _

variable [Fintype A] {z : Table.Map F.Tone} {U : Table.Map F.Tone → A → Mass F u}

theorem uniform (hU : AnalyticAt ℝ U z) :
    ∃ B > (0:ℝ), ∀ n : ℕ, ∀ (L : Placement.Layout F u u n) (c : Fin n → A),
      ∃ D > (0:ℝ), Strip.Geometric (fun x => read hA hu η o x
        (L.product η hA hu (fun i => U x (c i)))) z B D := by
  obtain ⟨B,hB,h⟩ := common ((analytic hA hu η o z).prod hU)
  exact ⟨B,hB,fun n L c => h _ (multilinear (L.product η hA hu) c _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
