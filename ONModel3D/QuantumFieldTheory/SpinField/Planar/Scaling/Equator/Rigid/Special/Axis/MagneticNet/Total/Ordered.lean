module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Euclidean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Euclidean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading

/-! The ordered Markov pairing extends to arbitrary square-integrable
left endpoints. Removing the cutoff then tests untruncated products. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Margin
open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open Probe (Letter Traces chain increments level_pos level_top)
open Recovery.Plane (Realization space stationary vacuum vacuum_ae)
open Recovery.Plane.Embedding (translation)
open Margin.Sequence (Reading Steps value)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move)
open NonGaussian.Charge.Truncation (clip)
open Equator.Loop.Time
open scoped Topology InnerProductSpace ComplexConjugate

private theorem ordered_increments_pos {k : ℕ} {s : Fin k → ℝ}
    (hs : ∀ i, 0 < s i) (hmono : StrictMono s) (i : Fin k) : 0 < increments s i := by
  let y : Config 2 k := fun j => Pi.single 0 (s j)
  have hy : y ∈ orderedPositiveTimeRegion 2 k := by
    intro j
    change 0 < y j 0 ∧ ∀ l : Fin k, j < l → y j 0 < y l 0
    simp only [y, Pi.single_eq_same]
    exact ⟨hs j, fun _ hj => hmono hj⟩
  simpa only [y, Pi.single_eq_same] using Transfer.increments_pos hy i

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

local notation "C" => clock r hν hS ha hl hn hu hv ht he

theorem chain_inner_ordered {k : ℕ} (B : Fin k → Reading Q zeroRecord) (u : space Q)
    (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) (hmono : StrictMono s) :
    ⟪u, chain C (vacuum Q) k (fun i => Complex.I * ((increments s i : ℝ) : ℂ))
      (fun i => (B i).multiplier)⟫_ℂ =
      ∫ w, star (u.val w) * ((∏ i, (B i).value (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure := by
  let D (x : ℝ) := translation hν hS ha hl (Pi.single 0 x)
  have hpos := ordered_increments_pos hs hmono
  have hsteps : ∀ b ∈ Transfer.orderedSteps 0 s B, 0 < b.1 := by
    rw [Transfer.orderedSteps_zero]
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact hpos i
  have hC (i : Fin k) : C (Complex.I * ((increments s i : ℝ) : ℂ)) = D (increments s i) := by
    rw [mul_comm Complex.I]
    exact Margin.clock_heat r hν hS ha hl hn hu hv ht he (hpos i)
  have hx := Margin.Sequence.expect hν hS ha hl hn
    (Reading.one Q zeroRecord) (Transfer.orderedSteps 0 s B) hsteps u (vacuum Q)
  rw [Reading.one_multiplier] at hx
  rw [Transfer.chain_eq_word C D _ _ B hC, ← Transfer.orderedSteps_zero, hx]
  apply integral_congr_ae
  filter_upwards [Margin.Sequence.value_congr hν hS ha hl (Transfer.orderedSteps 0 s B)
    (vacuum_ae Q) 0] with w hw
  have hone : (Reading.one Q zeroRecord).value w = 1 := rfl
  rw [hw, Transfer.value_orderedSteps, Complex.ofReal_prod, hone, Complex.ofReal_one, mul_one]
  rfl

variable {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (hM : Reconstructs Q M W) (T : Traces hM.1)

include hp hQ hq h₂ hy hd

theorem ordered_product_inner_zero (u : space Q)
    (hraw : ∀ (k : ℕ) (b : Fin k → Letter) (d : Fin k → ℝ), (∀ i, 0 < d i) →
      Tendsto (fun n => ⟪u, chain C (vacuum Q) k (fun i => Complex.I * (d i : ℂ))
        (fun i => T.op (b i) (level_pos n))⟫_ℂ) atTop (𝓝 0))
    (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) (hmono : StrictMono s) :
    (∫ w, star (u.val w) * ((∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let g (i : Fin k) (w : Field 2) :=
    T.read (b i).color (b i).level (b i).point.2 (move (Pi.single 0 (s i)) w)
  have hm (i : Fin k) : AEStronglyMeasurable (g i) Q.toMeasure :=
    (((T.measurable (b i).color (b i).level (b i).point.2).mono zeroRecord_le le_rfl).comp
      (stationary hν hS ha hl (Pi.single 0 (s i))).measurable).aestronglyMeasurable
  have hG : MemLp (fun w => ∏ i, g i w) 2 Q.toMeasure :=
    product_memLp hν hS ha hl hp hQ hM.1 (zero_lt_one.trans hq) h₂ hy hd T b s
  have hlim := (weighted_product_clip_limit (Lp.memLp u.val) hm hG).comp level_top
  have hz := hraw k b (increments s) (ordered_increments_pos hs hmono)
  have hze (n : ℕ) : ⟪u, chain C (vacuum Q) k (fun i => Complex.I * ((increments s i : ℝ) : ℂ))
      (fun i => T.op (b i) (level_pos n))⟫_ℂ =
      ∫ w, conj (u.val w) * ((∏ i, clip ((n : ℝ)+1) (g i w) : ℝ) : ℂ) ∂Q.toMeasure := by
    simpa only [Traces.op, Traces.observation, Probe.trim, Function.comp_def, starRingEnd_apply, g] using
      chain_inner_ordered r hν hS ha hl hn hu hv ht he
        (fun i => T.observation (b i) (level_pos n)) u s hs hmono
  exact tendsto_nhds_unique hlim (hz.congr hze)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
