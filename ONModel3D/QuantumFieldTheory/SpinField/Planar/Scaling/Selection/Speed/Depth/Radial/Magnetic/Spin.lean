module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Frame
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field Letter.Packet.Field.Annulus.Symmetry
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (state)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ d z : ℝ} {n m L : ℕ} {ψ : RealTest}

open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (Measured)

variable {Q' : FieldLaw 2} {Δ' : ℝ}

private theorem size (n : ℕ) (f : Fin 2 → RealTest) (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    ∃ L : ℕ, 2*n < L ∧ ∀ j, tsupport ⇑(f j) ⊆ {x | ‖x‖ ≤ (L:ℝ)/4} := by
  have hc : IsCompact (⋃ j, tsupport ⇑(f j)) := isCompact_iUnion (fun j => hf j)
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (4*R)
  let L := 2*n+N+1
  refine ⟨L,by unfold L; omega,?_⟩
  intro j x hx
  have hu : (N:ℝ) ≤ L := by exact_mod_cast (show N ≤ L by unfold L; omega)
  exact (hR x (Set.mem_iUnion.mpr ⟨j,hx⟩)).trans (by linarith)

/-- With the smaller conformal dimension as the common unit, the
same finite alphabet gives matching characteristic functions. -/
theorem compare (v : Source Q Δ m A) (v' : Source Q' Δ' m A)
    (hΔ : 0 < Δ) (hΔ' : Δ' < 1) (hd : Δ ≤ Δ')
    (hf : Full (normalizedKernel Q) Δ) (hf' : Full (normalizedKernel Q') Δ')
    (hU : v'.U.letter = v.U.letter) (hq : v'.q = v.q)
    (h₀ : ∃ (n : ℕ) (g : (↥(box n) → A) → ℝ),
      ⟪(v.cylinder g).read v.system,state (normalizedKernel Q) Δ 0⟫ ≠ 0) :
    ∃ c, CharacteristicScale (normalizedLaw Q) (normalizedLaw Q') c := by
  obtain ⟨n,g,hg,h₁⟩ := v.frame_of_nonzero h₀
  obtain ⟨ho,_⟩ := hg v rfl
  obtain ⟨ho',z,hz⟩ := hg v' hU
  refine ⟨if Δ = Δ' then z else 0,?_⟩
  intro f hs
  obtain ⟨L,hL,hfL⟩ := size n f hs
  obtain ⟨ψ,hn,hm,hc,hz₀,hu,hb,hp⟩ := Unity.exists_bump (by omega : 0 < L)
  have ht := v.recover hf (hd.trans_lt hΔ') le_rfl hΔ g ho h₁ f hL hn hm hc hz₀ hu hb hp hfL
  have ht' := v'.recover hf' hΔ' hd hΔ g ho' hz f hL hn hm hc hz₀ hu hb hp hfL
  rw [hq] at ht'
  have he := tendsto_nhds_unique ht ht'
  simpa only [characteristic,ite_true,one_mul] using he

/-- A common letter law and its action on the alphabet identify
the original cluster. For each field a single finite reading with
nonzero spin overlap suffices. -/
theorem identify {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hQ' : Q' ∈ clusterLaws ν S p)
    (v : Source Q (dimension p Q) m A) (v' : Source Q' (dimension p Q') m A)
    (hU : v'.U.letter = v.U.letter) (hq : v'.q = v.q)
    (h₀ : ∃ (n : ℕ) (g : (↥(box n) → A) → ℝ),
      ⟪(v.cylinder g).read v.system,state (normalizedKernel Q) (dimension p Q) 0⟫ ≠ 0)
    (h₁ : ∃ (n : ℕ) (g : (↥(box n) → A) → ℝ),
      ⟪(v'.cylinder g).read v'.system,state (normalizedKernel Q') (dimension p Q') 0⟫ ≠ 0) :
    Q = Q' := by
  obtain ⟨hl,hu,hf⟩ := measured hν hS hp hw hQ
  obtain ⟨hl',hu',hf'⟩ := measured hν hS hp hw hQ'
  rcases le_total (dimension p Q) (dimension p Q') with h | h
  · obtain ⟨_,he⟩ := compare v v' (by linarith only [hl]) (by linarith only [hu'])
      h hf hf' hU hq h₀
    exact law hν hS hp hQ hQ' he
  · obtain ⟨_,he⟩ := compare v' v (by linarith only [hl']) (by linarith only [hu])
      h hf' hf hU.symm hq.symm h₁
    exact (law hν hS hp hQ' hQ he).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
