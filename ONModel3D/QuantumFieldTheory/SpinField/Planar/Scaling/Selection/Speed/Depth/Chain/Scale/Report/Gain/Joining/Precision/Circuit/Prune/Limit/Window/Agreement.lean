module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Window.Exterior

/-! Window agreement is linear in the interior state. The smooth block is kept fixed throughout. -/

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

structure Agreement (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (K : Kernel 2) (b : Block) (X : Mark.Space ℝ) : Prop where
  integrable : Integrable (placedValue K δ b X)
  limit : Tendsto (fieldPair μ V δ ℓ c b X) atTop (𝓝 (∫ z, placedValue K δ b X z))

theorem zero_agreement (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ ℓ c : ℝ) (K : Kernel 2) (b : Block) : Agreement μ V δ ℓ c K b 0 := by
  have h : placedValue K δ b 0 = 0 := by
    funext z
    simp [placedValue,density]
  constructor
  · rw [h]
    exact integrable_zero _ _ _
  have h₀ : fieldPair μ V δ ℓ c b 0 = 0 := by
    funext n
    simp [fieldPair]
  rw [h₀,h]
  simp only [Pi.zero_apply,integral_zero]
  exact tendsto_const_nhds

theorem Agreement.add (h : Agreement μ V δ ℓ c K b X) (g : Agreement μ V δ ℓ c K b Y)
    (hb : MemLp b.value 2 μ₀) : Agreement μ V δ ℓ c K b (X+Y) := by
  constructor
  · rw [placed_add]
    exact h.integrable.add g.integrable
  rw [field_add _ _ _ _ _ _ hb,placed_add]
  simp only [Pi.add_apply,integral_add h.integrable g.integrable]
  exact h.limit.add g.limit

theorem Agreement.smul (h : Agreement μ V δ ℓ c K b X) (r : ℝ) :
    Agreement μ V δ ℓ c K b (r • X) := by
  constructor
  · rw [placed_smul]
    exact h.integrable.smul r
  rw [field_smul,placed_smul]
  simp only [Pi.smul_apply,integral_smul]
  exact h.limit.const_smul r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
