module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! The geometric action of the physical modular boost and reflection
at a supporting power. The stabilizer and the actual magnetic zero-time
embedding are taken on the same realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (stabilizer mem_stabilizer ambient Magnetic Frames)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open Recovery.Plane.Cone.Physical (translation_vacuum)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hq : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))

local notation "Ω" => origin hν (nested_le U hv) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hv) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hv) (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

include hp hq hhi hy hd in
theorem physical_modular {D : VonNeumannAlgebra H}
    (m : Light.Symmetry.Magnetic Ω N J D) (f : Frames Ω N J D) :
    (∀ s > 0, ∀ O, IsOpen O →
      conjugate (boostAt (G).vacuum ((G).net.cut 0) s) ((G).net.alg O) =
        (G).net.alg (boost s '' O)) ∧
    ∀ O, IsOpen O → (mirror (G).base).image ((G).net.alg O) = (G).net.alg (reflect ⁻¹' O) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨M,W,hM,_,_⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  obtain ⟨P,I,heq,⟨K⟩,hL,_,hNorm⟩ :=
    on_physical r hν hS ha hl hu hv ht he hp hM hq hhi hy hd hr had hA hw
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hamb := ambient hν hS ha hl hn hu hv ht he
  let U₀ := stabilizer N J
  have hΩ (u : U₀) : u.val Ω = Ω := m.fixed u.property
  have hm (u : U₀) (B : Set ℂ) (ho : IsOpen B) : conjugate u.val (N B) = N B :=
    (mem_stabilizer.mp u.property).2 B ho
  have hf (x : H) : (∀ u : U₀, u.val x = x) ↔ x ∈ Set.range I := by
    rw [heq]
    exact m.fixed_iff hamb f x
  have hfield (u : U₀) (O : Set Point) (ho : IsOpen O) :
      conjugate u.val ((G).net.alg O) ≤ (G).net.alg O :=
    ((Null.grid_spatial_symmetry g u.val (hΩ u) (hm u)
      (Light.Symmetry.parallel r hν hS ha hl hn hu hv ht he m u)).2 O ho).le
  have htv := translation_vacuum hν hv (ht.mono_left hu)
  have hs := Null.spectrum hν hv (ht.mono_left hu)
  refine physical_open hν hS ha hl hn hu hv ht he
    (m.commutes hamb) (m.orbit hamb) hΩ (fun u B ho => (hm u B ho).le) ?_ ?_
  · intro s hpos p L hL' Y
    exact fixed_transport hL K g.covariant htv hs hNorm
      (fun u : U₀ => u.val) hf hfield hpos p L hL' Y
  · intro p L hL' Y hY hy
    exact Mirror.fixed_forward hL K g.covariant htv hs hNorm
      (fun u : U₀ => u.val) hf hfield p L hL' hY hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
