module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Integral

/-! Linearity of the compact-window densities and their field pairings on the magnetic polynomial space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network.Flow
open Network.Flow.Mark (Leg token)
open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_mono)
open Letter.Packet.Field.Annulus (band)
open Spherical (Hall Data)
open scoped Topology Classical RealInnerProductSpace

variable {μ : FieldLaw 2} {δ c ℓ R : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {ψ : RealTest}
    {n : ℕ} {w : Fin n → Leg} {a : Spacing} {p : Point 2}
    {f g : Leg → Prop} {X Y : Mark.Space ℝ} {U : Set (Point 2)}
local notation "μ₀" => μ.toMeasure
open Network
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window (density integrate)
open QFTInfra.Foundation (Config)

variable {b : Block}

local notation "E₀" => eval μ V δ ℓ c

def placedValue (K : Kernel 2) (δ : ℝ) (b : Block) (X : Mark.Space ℝ) :=
  density b (fun t => Mobius.Table.value K (t * Mark.encode δ X))

def fieldPair (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (b : Block) (X : Mark.Space ℝ) (n : ℕ) :=
  ∫ ω, b.value ω * eval μ V δ ℓ c n X ω ∂μ.toMeasure

theorem placed_add (K : Kernel 2) (δ : ℝ) (b : Block) (X Y : Mark.Space ℝ) :
    placedValue K δ b (X+Y) = placedValue K δ b X + placedValue K δ b Y := by
  funext z
  simp only [placedValue,density,map_add,mul_add,Pi.add_apply,add_mul]

theorem placed_smul (K : Kernel 2) (δ : ℝ) (b : Block) (r : ℝ) (X : Mark.Space ℝ) :
    placedValue K δ b (r • X) = r • placedValue K δ b X := by
  funext z
  simp only [placedValue,density,map_smul,mul_smul_comm,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem field_add (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ) (X Y : Mark.Space ℝ)
    (hb : MemLp b.value 2 μ₀) :
    fieldPair μ V δ ℓ c b (X+Y) = fieldPair μ V δ ℓ c b X + fieldPair μ V δ ℓ c b Y := by
  funext n
  simp only [fieldPair,map_add,Pi.add_apply,mul_add]
  exact integral_add (hb.integrable_mul (eval_capped μ V δ ℓ c n X).mem)
    (hb.integrable_mul (eval_capped μ V δ ℓ c n Y).mem)

theorem field_smul (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (b : Block) (r : ℝ) (X : Mark.Space ℝ) :
    fieldPair μ V δ ℓ c b (r • X) = r • fieldPair μ V δ ℓ c b X := by
  funext n
  simp only [fieldPair,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
