module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Place

/-! Move the entire local drawing and the compact exterior block to the common positive spacing. Each spectator coefficient cancels against its magnetic scaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Book Agrees Similar encode word)
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes Insertion exclusion free_irrefl)
open Mobius.Table (Kit)
open Critical (Spacing)
open Equator.Rigid (normalizedKernel)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {Δ u v : ℝ} {w z : Flow.Family}
    {k : Kit κ} {Q : FieldLaw 2}

open Mobius.Table (kids_eq tree_stretch kids_data monic stretch push_X value_stretch
  clean_mul clean_monic Clean)
open QFTInfra.Foundation (Config)
open Letter.Period.Magnetic.Initial.Window (integrate integrate_place)
open Stress.Shear.Net.Window (mass)
open Stress.Multiple.Expansion.Window (Block)
open MvPolynomial (smul_eq_C_mul)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Filter MeasureTheory
variable {T : Mobius.Table} {U O : Set (Point 2)} {n : ℕ}

theorem reading_stretch [Fintype κ] (a : Spacing) (Q : FieldLaw 2) (Δ : ℝ)
    (k : Kit κ) (F : Frame κ) (w : Flow.Family) :
    Free.reading Q Δ k F.ratio.val (Free.data (Slot.shrinkBy a w)) =
      stretch Δ a.val (Free.reading Q Δ k F.ratio.val (Free.data w)) := by
  have h : kinds (Slot.shrinkBy a w) = kinds w := funext fun i => Item.marks_scale a (w.2 i)
  unfold Free.data
  rw [h]
  change Free.reading Q Δ k F.ratio.val (draw (kinds w) (Item.scale a ∘ w.2)) = _
  rw [draw_scale,Free.reading,Free.reading,kids_data, map_prod]
  exact prod_congr rfl fun i _ => tree_stretch _ _ _ F.ratio.property a.property _ _ _

theorem stretch_monic (a : Spacing) (Δ : ℝ) (c : Fin n → Fin 2) (x : Config 2 n) :
    stretch Δ a.val (monic c x) = (a.val^Δ)^n • monic c (a.val • x) := by
  simp only [stretch,monic,map_prod,push_X,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,smul_eq_C_mul,map_pow,Pi.smul_apply]

theorem integrate_stretch
    (hk : (Stress.magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (ht : T ∈ Clean U) (hd : Disjoint U O) (a : Spacing) (b : Block)
    (hb : ∀ i, tsupport ⇑(b.f i) ⊆ O) :
    integrate (b.place Δ a 0) (fun t => Mobius.Table.value (normalizedKernel Q)
      (stretch Δ a.val T * t)) =
    integrate b (fun t => Mobius.Table.value (normalizedKernel Q) (T * t)) := by
  rw [integrate_place]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_config b.n] with x hx
  change ((a.val^Δ)^b.n * Mobius.Table.value (normalizedKernel Q) (stretch Δ a.val T *
    monic b.l (Letter.Period.Magnetic.Initial.Window.image a 0 x))) * Stress.Shear.Net.Window.mass b.f x =
      Mobius.Table.value (normalizedKernel Q) (T * monic b.l x) * Stress.Shear.Net.Window.mass b.f x
  by_cases h : Stress.Shear.Net.Window.mass b.f x = 0
  · rw [h,mul_zero,mul_zero]
  have hw := clean_mul ht (clean_monic b.l hx
    (fun i => hb i (subset_tsupport _ (prod_ne_zero_iff.mp h i (mem_univ _))))) hd
  refine congrArg (· * Stress.Shear.Net.Window.mass b.f x) ?_
  have he : Letter.Period.Magnetic.Initial.Window.image a 0 x = a.val • x :=
    funext fun _ => add_zero _
  rw [he,← value_stretch hk a.property hw,map_mul (stretch Δ a.val),stretch_monic,mul_smul_comm,
    map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
