module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Stationary

/-! The central sample of a joint jet is homogeneous, calibrated,
and priced on all finite panel tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

def row (R : ℕ → ℕ) (F : Laws A X S) (s n : ℕ) (x : X) := F s x n (R s)

namespace Series

variable (h : Series l R β hc hκ hq hh D hN hs u w r Y F)

include h in
theorem graded (s n : ℕ) : Ray.graded (n+1) (row R F s n) :=
  ((h.built s).backward n (R s)).law (u n)

include h in
theorem calibrated (n : ℕ) :
    ∀ᶠ s in l, ∀ x, Reverse.center D hN (hs s) (row R F s n x) =
      if n+1 = 1 then x else 0 := by
  filter_upwards [(h.stage n).equations h.built] with s he x
  simpa only [row,Nat.succ.injEq] using (he x).2.2

include h in
theorem priced [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] {z : ℕ → ℤ → Letters A} (hz : ∀ᶠ s in l, q s (R s) = z s 0) :
    Ray.priced l (fun s => z s 0) (row R F) := by
  intro n
  obtain ⟨j,t,_,hb⟩ := (h.stage n).backward h.built
  obtain ⟨C,hC,hb⟩ := hb 1 one_pos _ (maximum_pos (u n))
  refine ⟨j,t,C,hC.le,?_⟩
  filter_upwards [hb,hz] with s hb hs x hx
  have h₀ := hb x (factor_le _ _ hx) (R s) (by omega)
  simpa only [row,hs,sub_self,discount,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using! h₀

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
