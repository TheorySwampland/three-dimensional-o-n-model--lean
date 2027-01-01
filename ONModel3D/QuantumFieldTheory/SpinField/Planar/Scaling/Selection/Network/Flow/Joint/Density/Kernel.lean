module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Actual

/-! Both actual propagators and the actual point mode agree with the measured printed words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ
open Letter.Period.Magnetic.Print (Character)
open Mark (Book Similar Center Dilates moment)
open scoped Matrix Classical

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    {D : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {T : Fin r → J}
    {s : F.Solvable τ N r o V} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {d : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Family → Point 2 → J} {m : J}

local notation "Y₀" => word D M π o u x
local notation "P₀" => matrixRead D M π u x
local notation "A₀" => result D M π T u x
local notation "D₀" => Matrix.of (Book.entry d)
local notation "q₀" => χ F.ratio.val
local notation "e₀" => χ ((F.period^N.soft)⁻¹)
local notation "W₀" => Wall.pointColumn F L (e₀)
local notation "H₀" => F.halo N s.motor.density s.motor.density_weight s.motor.zeroth s.motor.zeroth_weight
local notation "X₀" => endpoints D M π s.motor u x
local notation "U₀" => π ∘ read o u x D M (F.husks N s.motor.zeroth s.motor.zeroth_weight)
local notation "R₀" => fun t => sumOf (Annulus.near F N (moment L) I (e₀) m t)

namespace Actual

variable (a : Actual s u x D M π T b L d χ I)

include a

theorem point_kernel :
    Annulus.Kernel F (Y₀) (q₀) (D₀) (P₀ (F.propagator s.ladder rfl s.climb rfl)) := by
  intro i j
  have hp := propagator D M π a.analytic a.base s.twin rfl s.climb rfl a.paid i j
  refine hp.congr fun n => ?_
  have hχ := a.gauged.first (s := s) a.analytic a.base a.paid n
  change π (factor u x D M s.motor.first n) *
    (bridgeMatrix F (Y₀) (n+1) * P₀ s.twin) i j = _
  rw [hχ,a.dual]
  rfl

omit [Nonempty κ] in
theorem vacuum_kernel :
    Annulus.Kernel F (Y₀) 1 (D₀) (P₀ (F.propagator s.ladder rfl (F.flat o) rfl)) := by
  intro i j
  have hp := propagator D M π a.analytic a.base s.twin rfl (F.flat o) rfl a.paid i j
  refine hp.congr fun n => ?_
  rw [factor_flat,map_one,a.dual,Annulus.mode,one_pow,one_smul,one_mul]
  rfl

omit [Nonempty κ] in
theorem stress (c : Fin 2) (k l : Fin F.ends.count) (n : ℕ) :
    Y₀ (F.stem N l (F.sample N k c,n)) = Y₀ (F.bridge k l (n+1)) := by
  obtain ⟨_,hd⟩ := a.scaled
  exact Wall.stress a.fit a.printed hd a.ample a.placement c k l n

omit [Nonempty κ] in
theorem pointColumn (c : Fin 2) :
    W₀ c = Annulus.inputRow F N c
      (fun t => e₀ * moment L (Annulus.plain t)) := by
  funext i
  have ht : Mark.top F L (Mark.phi J c) i =
      ∑ k, algebraMap ℝ J (F.ends.left i k) •
        Mark.view L (F.topWord k Frame.unit.2) (Mark.phi J c) := by
    change Mark.row F L i (Mark.phi J c) = _
    rw [Mark.row,LinearMap.sum_apply]
    rfl
  rw [Wall.pointColumn,ht,Finset.mul_sum,Annulus.inputRow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul,mul_left_comm,Algebra.smul_def]
  simp only [Frame.sample,Annulus.plain,a.ample.margins.core_eq,Mark.phi,Mark.view_word]
  rfl

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
