module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.ExtendSpan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Disk

/-! A local operator is approximated by one bounded net before
the plate depth is sent to zero. No uniformity of the cap norm
in that depth is required. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin localNet Hilbert nested_le)
open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical (disc)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Purity.Insert (Grid Column)
open Cylinder (point EdgeBound)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g) {V : Point 2 → Point 2} {s b a : ℝ}

local notation "N" => localNet hν (nested_le U hW) g.tends
local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "p" => heat d.space.clock


open Thermal.Dose.Transport.Physical
open Cylinder (cap depth depth_pos depth_le depth_limit sidePrice)

local notation "P₀" => Thermal.Dose.Transport.Physical.upper hν hW g.tends

set_option maxHeartbeats 1200000 in
theorem extend (hV : Continuous V) (hs : 0 < s) (he : s = 3*b)
    (ha : 0 < a) (ha' : 40*a < s/100) (x : H) (L : H →L[ℂ] ℂ)
    (hseed : ∀ A ∈ Bright.contractions (N (disc a)) P₀, ∀ n,
      L (A Ω) + boundary s (depth s n) (below hW X V s b x A)
        (above hW X V s b (p (s-b) x) A) = 0)
    {A : H →L[ℂ] H} (hA : A ∈ N (disc a)) :
    Tendsto (fun n => cap s (depth s n) (above hW X V s b (p (s-b) x) A) -
      cap s (depth s n) (below hW X V s b x A)) atTop (𝓝 (L (A Ω))) := by
  classical
  obtain ⟨C,hC,hbound⟩ := edge c hn hW d X hV hs he ha ha' x
  have hg := d.generates_at c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale a
  obtain ⟨B,hB,hb⟩ := hg.bounded d.heated hA (lt_add_one ‖A‖)
  have ht := (depth_limit s).const_mul (2*sidePrice s*(C*(‖A‖+1)))
  rw [mul_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ht)
  intro n
  rw [norm_sub_rev]
  have h₁ := depth_pos hs n
  have h₂ := depth_le hs n
  let w := p (s-b) x
  exact estimate (M := N (disc a)) (P := P₀) («Ω» := Ω)
    (F := below hW X V s b x) (G := above hW X V s b w)
    hs h₁ (regular hW X hV hs he h₁ h₂ x w)
    (fun Y hy => hbound Y hy _ h₁ h₂)
    (below_add hW X V s b x) (above_add hW X V s b w)
    (below_smul hW X V s b x) (above_smul hW X V s b w)
    L (fun Y hy => hseed Y hy n) hC hB (hb Ω).1
    (cap_tendsto hW X hV hs he h₁ h₂ x w (B := B) (A := A) (hb Ω).1 (hb w).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
