module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend the original two-box reading through each open slab.
The tensor itself is unchanged when the bounding boxes move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical

open Filter StatisticalMechanics NonGaussian Critical Metric
open MeasureTheory (ProbabilityMeasure)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Axis.Purity.Insert (Grid Column Location)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled tensorAt Mark Dual)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t}
    {W : Ultrafilter (ℕ × ℕ)} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {b r c s d L B : ℝ} {y : Location} {Λ : Table →ₗ[ℝ] ℝ}
    {x w z u : Hilbert hν (nested_le U hW) g.tends}
    {K : Column g}

def tensor (K : Column g) (Λ : Table →ₗ[ℝ] ℝ) : Location → Planar.Stress.Tensor :=
  tensorAt Λ K.Δ K.table (Fin.elim0 : Fin 0 → Mark) 0

structure Session (K : Column g) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (s c b r : ℝ) (Λ : Table →ₗ[ℝ] ℝ)
    (w x z u : Hilbert hν (nested_le U hW) g.tends) : Prop where
  positive : 0 < s
  ratio : s = 3*c
  central : b < s/20
  remote : r < s/100
  view : Dual.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ b r (s • QFTInfra.CFT.axis 2) Λ
  read : Slab g hW s c Λ w x z u

namespace Session

variable (h : Session K hW s c b r Λ w x z u)

include h in
theorem window (hd : 0 < d) (hd' : d ≤ s/50) (hw : Window s d L B) :
    Dual.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ (L/10) ((2*s-B)/10)
      ((2*s) • QFTInfra.CFT.axis 2) Λ := by
  have hp := hw.bounds h.positive hd hd'
  have hv := h.view
  exact ⟨hv.raw,hv.probe,hv.fixed,hv.cluster,hv.scales,hv.dimension,
    by linarith only [hp.1,h.positive],by linarith only [hp.2,h.positive],hv.stress,hv.templates,
    (h.read.priced h.positive h.ratio).refit hv.observer hv.cluster h.positive h.central
      hv.remote h.remote hd hd' hw⟩

include h in
theorem entry (hp : 0 < |y 2-s|) (hs : |y 2-s| ≤ s/40) (i j : Fin 3) :
    Tendsto (fun e => Λ (Table.place y
      (Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ e (K.table i j)))) (𝓝[>] (0:ℝ))
      (𝓝 (tensor K Λ y i j)) := by
  let d := 3*|y 2-s|/4
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ s/50 := by unfold d; linarith only [hs,h.positive]
  rcases lt_or_ge (y 2) s with hy|hy
  · have hv := h.window hd hd' (L := s-2*d) (B := s-d/2) (.inl ⟨rfl,rfl⟩)
    apply hv.entry_limit _ i j
    apply Window.free <;> unfold d <;> rw [abs_of_neg (sub_neg.mpr hy)] <;> linarith
  have hv := h.window hd hd' (L := s+d/2) (B := s+2*d) (.inr ⟨rfl,rfl⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hp
  apply hv.entry_limit _ i j
  apply Window.free <;> unfold d <;> rw [abs_of_nonneg (sub_nonneg.mpr hy)] <;> linarith

include h in
theorem early (hy : 0 < s-y 2) (hy' : s-y 2 ≤ s/40) (i j : Fin 3) :
    tensor K Λ y i j = (Opening.element hW K i j y (s-y 2) (y 2-c) w x).re := by
  have hh : c < y 2 := by linarith only [h.ratio,h.positive,hy']
  have he : |y 2-s| = s-y 2 := by rw [abs_of_neg (by linarith),neg_sub]
  exact tendsto_nhds_unique
    (h.entry (y := y) (by rwa [he]) (by rwa [he]) i j)
    ((h.read.early hh (sub_pos.mp hy)).entry K hy (sub_pos.mpr hh) i j)

include h in
theorem late (hy : 0 < y 2-s) (hy' : y 2-s ≤ s/40) (i j : Fin 3) :
    tensor K Λ y i j = (Opening.element hW K i j y c (y 2-s) z u).re := by
  have he : |y 2-s| = y 2-s := abs_of_pos hy
  exact tendsto_nhds_unique
    (h.entry (y := y) (by rwa [he]) (by rwa [he]) i j)
    ((h.read.late (y := y) (sub_pos.mp hy)).entry K (by linarith only [h.ratio,h.positive]) hy i j)

end Session

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical
end
