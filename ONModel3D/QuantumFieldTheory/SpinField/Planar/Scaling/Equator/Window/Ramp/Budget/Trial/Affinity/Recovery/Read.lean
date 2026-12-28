module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Physical

/-! Lift the observed bond-table pair and its test to two
angular configurations. The second restriction can be reversed
without altering the integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState kernel kernel_nonneg kernel_support continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Stress.Fixed.Gap.Arm.Uncolored (coord value sample_kernel)
open Shift (Pair Test)

variable {Λ A B U V I O : Finset Site} {F : Pair}

variable (u : BondState A) (v : BondState B)

def weighted (F : Pair) : Pair := fun σ τ => kernel u σ * kernel v τ * F σ τ

def read (Λ : Finset Site) (u : BondState A) (v : BondState B) (F : Pair)
    (a b : ↥Λ → Circle) := weighted u v F (lattice Λ a) (lattice Λ b)

theorem continuous_weighted (hf : Test U V F) : Continuous (weighted u v F).uncurry :=
  (((continuous_kernel u).comp continuous_fst).mul
    ((continuous_kernel v).comp continuous_snd)).mul hf.continuous

theorem table_continuous {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Y → Y → ℝ} {f g : X → Y} (hg : Continuous G.uncurry) (hf : Continuous f)
    (hh : Continuous g) : Continuous (Function.uncurry fun a b => G (f a) (g b)) :=
  hg.comp ((hf.comp continuous_fst).prodMk (hh.comp continuous_snd))

theorem continuous_read (Λ : Finset Site) (hf : Test U V F) :
    Continuous (read Λ u v F).uncurry :=
  table_continuous (G := weighted u v F) (f := lattice Λ) (g := lattice Λ)
    (continuous_weighted u v hf) (lattice_continuous Λ) (lattice_continuous Λ)

theorem read_left (ha : A ⊆ Λ) (hu : U ⊆ A) (hf : Test U V F)
    (b z w : ↥Λ → Circle) (h : ∀ i ∈ region Λ A, z i = w i) :
    read Λ u v F z b = read Λ u v F w b := by
  have hk := sample_depends ha (kernel_support u) z w h
  have ht := sample_depends (hu.trans ha) (hf.left (lattice Λ b)) z w
    (fun i hi => h i (region_mono hu hi))
  exact congrArg₂ (· * ·) (congrArg (· * kernel v (lattice Λ b)) hk) ht

theorem read_right (hb : B ⊆ Λ) (hv : V ⊆ B) (hf : Test U V F)
    (a z w : ↥Λ → Circle) (h : ∀ i ∈ region Λ B, z i = w i) :
    read Λ u v F a z = read Λ u v F a w := by
  have hk := sample_depends hb (kernel_support v) z w h
  have ht := sample_depends (hv.trans hb) (hf.right (lattice Λ a)) z w
    (fun i hi => h i (region_mono hv hi))
  exact congrArg₂ (· * ·) (congrArg (kernel u (lattice Λ a) * ·) hk) ht

private theorem neg_coord (i : Fin 2) (z : Circle) : coord i (-z) = -coord i z := by
  unfold coord
  split <;> simp [XY.re,XY.im]

theorem kernel_neg (o : ↥Λ) (hb : B ⊆ Λ) (b : ↥Λ → Circle) :
    kernel v (lattice Λ (-b)) = kernel v (lattice Λ b) := by
  change sample Λ (kernel v) (-b) = sample Λ (kernel v) b
  rw [sample_kernel o hb, sample_kernel o hb]
  simp only [value,Pi.neg_apply,neg_coord,neg_mul_neg]

theorem read_neg (o : ↥Λ) (hb : B ⊆ Λ) (hv : V ⊆ B) (hf : Test U V F)
    (a b : ↥Λ → Circle) : read Λ u v F a (-b) = read Λ u v F a b := by
  have he : F (lattice Λ a) (lattice Λ (-b)) =
      F (lattice Λ a) (Relay.turn (-1) (lattice Λ b)) := by
    apply hf.right
    intro x hx
    have hi := hb (hv hx)
    rw [lattice,Relay.turn,lattice,fillRegion,fillRegion,dite_eq_left hi,dite_eq_left hi]
    change XY.point.symm ((-b) ⟨x,hi⟩) =
      XY.point.symm (-1 * XY.point (XY.point.symm (b ⟨x,hi⟩)))
    rw [Homeomorph.apply_symm_apply]
    exact congrArg XY.point.symm (congrFun (spin_minus_one b) ⟨x,hi⟩).symm
  unfold read weighted
  rw [kernel_neg v o hb,he,hf.neg_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
end
