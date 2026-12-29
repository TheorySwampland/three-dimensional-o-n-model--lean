module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Local

/-! Local bounded words and their adjoints realize the two limiting vacuum readings
in the actual past-cone algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Vacuum (moment)
open Equator.Loop.Time
open Light.Plane (Hilbert localNet origin time)
open Margin (wedgeCoordinates)
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization vacuum)
open Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

local notation "K" => Hilbert hν hv (ht.mono_left hu)
local notation "ι" => j r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ

theorem local_product {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    {G : Ground K} {T₀ : Translation K} (hT : T₀.Covariant G.net.alg)
    (htime : ∀ s : ℝ, T₀.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet G.net (Metric.ball y r))
    (w : List Letter) (hw : ∀ b ∈ w, b.Local) (n : ℕ) :
    ∃ B ∈ G.net.alg (wedgeCoordinates '' Transfer.past 1),
      (∀ x, B (ι x) = ι (T.product H n w x)) ∧
      ∀ x, star B (ι x) = ι (T.product H n w.reverse x) := by
  induction w with
  | nil =>
    refine ⟨1,one_mem _,?_,?_⟩
    · intro x
      rw [T.product_nil]
      rfl
    · intro x
      rw [List.reverse_nil,T.product_nil,star_one]
      rfl
  | cons b w ih =>
    obtain ⟨A,hA,hself,hhead⟩ := T.local_pulse r hν hS ha hl hn hu hv ht he hp hQ
      hq h₂ hy hd hT htime hball (hw b (List.mem_cons_self)) (level_pos n)
    obtain ⟨B,hB,htail,hrev⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    refine ⟨A * B,mul_mem hA hB,?_,?_⟩
    · intro x
      rw [mul_apply_eq_comp,htail,hhead,T.product_cons,mul_apply_eq_comp]
    · intro x
      have hstar : star (A * B) = star B * star A :=
        ContinuousLinearMap.adjoint_comp _ _
      rw [hstar,hself.star_eq,mul_apply_eq_comp,hhead,hrev,List.reverse_cons,
        T.product_append,mul_apply_eq_comp]
      rfl

theorem readings_mem {W : JointDistribution 2 (Fin 2)} (hM : Reconstructs Q M W)
    (T : Traces hM.1) (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    {G : Ground K} {T₀ : Translation K} (hT : T₀.Covariant G.net.alg)
    (htime : ∀ s : ℝ, T₀.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet G.net (Metric.ball y r))
    (hΩ : G.vacuum = origin hν hv (ht.mono_left hu))
    (w : List Letter) (hw : ∀ b ∈ w, b.Local) (b : Letter) {x : K}
    (hx : Tendsto (fun n => ι (T.pulse H b (level_pos n) (vacuum Q))) atTop (𝓝 x)) :
    (moment W (b.entry :: w.map Letter.entry),moment W (w.map Letter.entry ++ [b.entry])) ∈
      readings (G.net.alg (wedgeCoordinates '' Transfer.past 1)) G.vacuum x := by
  have hlim := T.pair_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd ι w b hx
  have hΩ' : G.vacuum = ι (vacuum Q) :=
    hΩ.trans (j_vacuum r hν hS ha hl hn hu hv ht he).symm
  apply (closed _ _ _).mem_of_tendsto hlim
  filter_upwards [] with n
  obtain ⟨B,hB,hf,hr⟩ := T.local_product r hν hS ha hl hn hu hv ht he hp hQ
    (zero_lt_one.trans hq) h₂ hy hd hT htime hball w hw n
  exact ⟨B,hB,by rw [hΩ',hf,hr]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
