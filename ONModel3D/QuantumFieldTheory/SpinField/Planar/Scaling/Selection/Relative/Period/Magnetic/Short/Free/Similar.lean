module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Translate

/-! A common affine change of all open legs preserves the functional
as soon as the ordinary kernels have the scalar dilation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M) (c : J)

open Critical (Spacing)
open Network.Flow (Sphere)
open Network.Flow.Mark (placeLeg affine token word Similar)

def scaling : Prop :=
  ∀ n (l : Fin n → Fin 2) (x : Cloud n), Function.Injective x → ∀ r : Spacing,
    φ (χ r.val)^n * φ (kernel a M (W ∘ l) (region (r.val • x))) =
      φ (kernel a M (W ∘ l) (region x))

def placed (g : Sphere) (w : Family) : Family :=
  ⟨w.1,fun i => .inl (placeLeg g (w.2 i).pin)⟩

theorem placed_center (g : Sphere) (w : Family) (i) :
    locations (placed g w) i = g.1 + g.2.val • locations w i := by
  change g.1 + g.2.val • (w.2 i).pin.1 = g.1 + g.2.val • (w.2 i).center
  cases w.2 i <;> rfl

theorem placed_unit (hc : ∀ x > 0, ∀ y > 0, χ (x*y) = χ x * χ y) (g : Sphere) (w : Family) :
    units χ (placed g w) = χ g.2.val ^ w.1 * units χ w := by
  have he (i) : χ ((placed g w).2 i).first = χ g.2.val * χ (w.2 i).first := by
    change χ (g.2.val * (w.2 i).pin.2.1.val) = _
    rw [hc _ g.2.property _ (w.2 i).pin.2.1.property]
    cases w.2 i <;> rfl
  rw [units]
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem place_value (h : Available s) (hc : ∀ x > 0, ∀ y > 0, χ (x*y) = χ x * χ y)
    (hs : scaling a M φ W χ) (g : Sphere) (w : Family) :
    value a M φ W χ c (placed g w) = value a M φ W χ c w := by
  have hpos : Function.Injective (locations (placed g w)) ↔ Function.Injective (locations w) := by
    have he (i j) : locations (placed g w) i = locations (placed g w) j ↔
        locations w i = locations w j := by
      rw [placed_center,placed_center,add_right_inj]
      exact (smul_right_injective _ g.2.property.ne').eq_iff
    exact ⟨fun H _ _ hij => H ((he _ _).mpr hij),fun H _ _ hij => H ((he _ _).mp hij)⟩
  simp only [value,hpos]
  split
  · rename_i hw
    have h₁ : Function.Injective (g.2.val • locations w : Cloud w.1) := by
      intro i j he
      exact hw ((smul_right_injective _ g.2.property.ne') he)
    have he : region (locations (placed g w)) =
        Smooth.translateReal g.1 (region (g.2.val • locations w)) := by
      funext i
      exact congrFun (placed_center g w i.1) i.2
    have hu := hs w.1 (fun i => (w.2 i).pin.2.2) (locations w) hw g.2
    rw [moment,moment,he]
    change c^w.1 * φ (units χ (placed g w) * kernel a M (tags W w)
      (Smooth.translateReal g.1 (region (g.2.val • locations w)))) = _
    rw [Smooth.kernel_translateReal a M h _ _
      (show region (g.2.val • locations w) ∈ separated _ from h₁),placed_unit a M χ hc]
    simp only [map_mul,map_pow]
    rw [mul_comm (φ (χ g.2.val)^w.1),mul_assoc]
    exact congrArg (fun y => c^w.1 * (φ (units χ w) * y)) hu
  rfl

theorem similar (h : Available s) (hc : ∀ x > 0, ∀ y > 0, χ (x*y) = χ x * χ y)
    (hs : scaling a M φ W χ) : Similar (functional a M φ W χ c) := by
  let L := functional a M φ W χ c
  refine Similar.of_single fun g m => ?_
  have hw (w : Family) : L (affine J g (word J w)) = L (word J w) := by
    have he : affine J g (word J w) = word J (placed g w) := by
      rw [Network.Flow.Mark.affine_product]
      rfl
    rw [he]
    change Network.Flow.Mark.moment L (placed g w) = Network.Flow.Mark.moment L w
    dsimp only [L]
    rw [functional_word,functional_word]
    exact place_value a M φ W χ c h hc hs g w
  have h₁ := hw (Network.Flow.Mark.Source.list id m)
  rw [Network.Flow.Mark.Source.list_word,Cut.Free.product,Multiset.map_id,
    Network.Flow.Mark.affine_single] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
