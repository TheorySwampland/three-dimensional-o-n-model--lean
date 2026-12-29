module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Reading

/-! Real diagonal tables may depend on the full light index while their digit region
is fixed at each physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Matrix UniqueCFT.Entropy Loop.Time.Light
open Recovery.Plane.Hole
open Plane (Bit)
open scoped Matrix.Norms.L2Operator

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (D : ℕ → Finset Bit) (f : ∀ p : Index, Pattern (D p.1) → ℝ)
    (hb : ∀ p w, |f p w| ≤ 1)

def varyingReading (p : Index) : Reading := ⟨D p.1,f p,hb p⟩

def varying : Table (fun p => D p.1) where
  matrix p := diagonal (fun w => (f p w : ℂ))
  bounded := ⟨1,fun p => by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hb p w⟩

def varyingWave : Ultra.sections Wave.Layer :=
  ⟨fun p => (varyingReading D f hb p).waveVector p,1,fun p =>
    Project.norm_read_le_one _ _ ((varyingReading D f hb p).abs_wave_le_one p)⟩

theorem varying_wave (V : Ultrafilter Index) :
    (varying D f hb).read V (Ultra.vector V Wave.state) = Ultra.vector V (varyingWave D f hb) := by
  rw [Table.read,Ultra.operator_vector]
  apply Ultra.vector_eq
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Ultra.act_apply]
  change (varying D f hb).family.val p (Wave.state.val p) =
    (varyingReading D f hb p).waveVector p
  by_cases hp : D p.1 ⊆ Patch.total p
  · rw [(varying D f hb).family_apply hp,varying,onRegion_diagonal']
    ext w
    change (toEuclideanCLM (𝕜 := ℂ) (n := Pattern (Patch.total p))
      (diagonal (fun q => (f p (Wave.restrictBits hp q) : ℂ))) (Wave.state.val p)).ofLp w =
      ((varyingReading D f hb p).waveVector p).ofLp w
    rw [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal,Reading.waveVector,Project.read_apply]
    have hfit : (varyingReading D f hb p).s ⊆ Patch.total p := hp
    rw [Reading.wave,dite_eq_left hfit,Complex.ofReal_mul]
    rfl
  · change Edge.Coarse.act (D p.1) _ p (Wave.state.val p) =
      (varyingReading D f hb p).waveVector p
    rw [Edge.Coarse.act,dite_eq_right hp,zero_apply]
    ext w
    change (0 : Wave.Layer p).ofLp w = ((varyingReading D f hb p).waveVector p).ofLp w
    rw [Reading.waveVector,Project.read_apply]
    have hfit : ¬(varyingReading D f hb p).s ⊆ Patch.total p := hp
    simp [Reading.wave,hfit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
