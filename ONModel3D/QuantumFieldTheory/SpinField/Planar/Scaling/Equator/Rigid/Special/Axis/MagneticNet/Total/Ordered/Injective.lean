module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered
import Mathlib.Data.Fin.Tuple.Sort

/-! A product of distinct positive-time readings can be sorted before applying the ordered identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Margin QFTInfra.WightmanAxiom
open Probe (Letter Traces chain level_pos)
open Recovery.Plane (Realization space vacuum)
open Selection.Letter.Packet.Field.Annulus (move)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (hM : Reconstructs Q M W) (T : Traces hM.1)

local notation "C" => clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem injective_product_inner_zero (u : space Q)
    (hraw : ∀ (k : ℕ) (b : Fin k → Letter) (d : Fin k → ℝ), (∀ i, 0 < d i) →
      Tendsto (fun n => ⟪u, chain C (vacuum Q) k (fun i => Complex.I * (d i : ℂ))
        (fun i => T.op (b i) (level_pos n))⟫_ℂ) atTop (𝓝 0))
    (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    (∫ w, star (u.val w) * ((∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let e := Tuple.sort s
  have hmono : StrictMono (s ∘ e) :=
    (Tuple.monotone_sort s).strictMono_of_injective (hi.comp e.injective)
  have hz := ordered_product_inner_zero r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd
    hM T u hraw k (b ∘ e) (s ∘ e) (fun i => hs (e i)) hmono
  have heq (w : Field 2) :
      (∏ i, T.read (b (e i)).color (b (e i)).level (b (e i)).point.2
        (move (Pi.single 0 (s (e i))) w)) =
      ∏ i, T.read (b i).color (b i).level (b i).point.2 (move (Pi.single 0 (s i)) w) :=
    Equiv.prod_comp e (fun i => T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w))
  simpa only [Function.comp_apply, heq] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
