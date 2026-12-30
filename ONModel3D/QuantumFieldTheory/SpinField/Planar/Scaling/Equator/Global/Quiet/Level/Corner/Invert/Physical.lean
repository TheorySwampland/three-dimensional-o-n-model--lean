module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic

/-! The conjugation of the unit disk on the physical plane. The stabilizer of
the magnetic space is the group of symmetries, and its invariant operators
localize in the exterior of every disk. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical Filter MeasureTheory Metric Set StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis (Trace.actual_grid)
open Equator.Rigid.Special.Axis.Dilation (Space Speed)
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (stabilizer mem_stabilizer ambient)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Thermal.Dose.Transport.Physical (inversion scaling physical_stage)
open UniqueCFT.Geometry.Pulse (develop isOpen_develop develop_image_preimage)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ

include hS ha hl hn he in
/-- Localization in the exterior of a disk with any centre. -/
theorem localize_ball {D : Subgroup (Motion (Hilbert hν v₀ τ))}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val (origin hν v₀ τ) = origin hν v₀ τ)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    (w : ℂ) {q R : ℝ} (hq : 0 < q) (hR : q < R) (L : VonNeumannAlgebra (Hilbert hν v₀ τ))
    (hstart : ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall w q)ᶜ).Nonempty ∧ N A ≤ L.commutant)
    (hfixed : ∀ x ∈ (closedBall w q)ᶜ, ∃ B : Set ℂ, IsOpen B ∧ x ∈ B ∧ Bornology.IsBounded B ∧
      ∀ X ∈ N B, Fixed D X → X ∈ L.commutant) : L ≤ N (ball w R) := by
  have ho := Planar.Recovery.Plane.Physical.outer hν hS ha hl hn hu hW ht he
    (A := closedBall w q) (B := ball w R) isBounded_closedBall isOpen_ball
    (nonempty_ball.mpr (hq.trans hR)) (by
      rw [isClosed_closedBall.closure_eq]
      exact closedBall_subset_ball hR)
  rw [isClosed_closedBall.closure_eq] at ho
  exact L.commutant_commutant.ge.trans ((anti (Equator.Rigid.Special.Axis.MagneticNet.Charge.fill_exterior
    hν hS ha hl hn hu hW ht he hd hcompact hΩ hm hq hstart hfixed)).trans ho)

/-- The physical plane with its dilations, the conjugation of the unit disk and
the stabilizer of the magnetic space. -/
theorem concentric (K : UniqueCFT.Modular.Inclusion.Kinematics G) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T) :
    Concentric N (stabilizer N J) (inversion h) (scaling h) := by
  have hs := physical_stage r hν hS ha hl hn hu hW ht he K S₀ h
  have hamb := ambient hν hS ha hl hn hu hW ht he
  have m := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  refine ⟨hamb.generated,fun hA hB hd => hamb.localize hA hd.symm,fun s A hA => ?_,fun u s x => ?_,
    hs.flip_scale,hs.inside⟩
  · have ho : IsOpen ((fun z : ℂ => Real.exp s • z) '' A) :=
      (Homeomorph.smulOfNeZero (Real.exp s) (Real.exp_ne_zero s)).isOpenMap A hA
    have h₁ := (h.dilates S₀).image s (develop A) (isOpen_develop hA)
    have h₂ := develop_image_preimage (Real.exp_ne_zero s) ((fun z : ℂ => Real.exp s • z) '' A)
    rw [preimage_image_eq _ (smul_right_injective ℂ (Real.exp_ne_zero s))] at h₂
    rw [h₂] at h₁
    rw [← g.plane hA, ← g.plane ho, planeNet_open _ hA, planeNet_open _ ho]
    exact h₁
  · exact (hs.rigid u.val (m.fixed u.property) fun b _ =>
      (mem_stabilizer.mp u.property).2 _ isOpen_ball).1 s x

/-- The conjugation of the unit disk reflects the planar net, once it separates
invariant operators near points outside a disk from the reflection of the disk. -/
theorem invert (K : UniqueCFT.Modular.Inclusion.Kinematics G) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T)
    (hs : Separates (planeNet (G).net) (stabilizer N J) (inversion h)) {A : Set ℂ} (hA : IsOpen A)
    (h₀ : 0 ∉ A) :
    (inversion h).image (planeNet (G).net A) = planeNet (G).net (Corner.flip ⁻¹' A) := by
  have hamb := ambient hν hS ha hl hn hu hW ht he
  have m := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have hN {B : Set ℂ} (hB : IsOpen B) : planeNet (G).net B = N B := g.plane hB
  have hm (u : stabilizer N J) (B : Set ℂ) (ho : IsOpen B) : conjugate u.val (N B) ≤ N B :=
    ((mem_stabilizer.mp u.property).2 B ho).le
  have hc := concentric r hν hS ha hl hn hu hW ht he K S₀ h
  have hs' : Separates N (stabilizer N J) (inversion h) := by
    intro w y q h₁ h₂
    obtain ⟨δ,hδ,hd⟩ := hs w y q h₁ h₂
    refine ⟨δ,hδ,fun B hB hu x b hb hx hf => ?_⟩
    rw [← hN isOpen_ball]
    exact hd B (by rwa [hN isOpen_ball]) hu x b hb hx hf
  have hf (x : ℂ) (hx : x ≠ 0) (ε : ℝ) (hε : 0 < ε) := fixed_of_separates hc hs'
    (fun hA hB hb hi _ hL hX => Equator.Rigid.Special.Axis.MagneticNet.Charge.plane_fill hν hS ha hl hn hu hW
      ht he (m.commutes hamb) (m.orbit hamb) (fun u => m.fixed u.property) hm hA hB hb hi hL hX)
    (fun w b R hb hR => by
      have ho := Planar.Recovery.Plane.Physical.outer hν hS ha hl hn hu hW ht he
        (A := closedBall w b) (B := ball w R) isBounded_closedBall isOpen_ball
        (nonempty_ball.mpr (hb.trans hR)) (by
          rw [isClosed_closedBall.closure_eq]
          exact closedBall_subset_ball hR)
      rwa [isClosed_closedBall.closure_eq] at ho) hx hε
  rw [hN hA, hN (isOpen_flip hA h₀)]
  exact Reflects.image_open ⟨hc,fun w _ _ hq hR L h₁ h₂ => localize_ball hν hS ha hl hn hu hW ht he
    (m.commutes hamb) (m.orbit hamb) (fun u => m.fixed u.property) hm w hq hR L h₁ h₂,
    fun x hx _ ε hε => hf x hx ε hε⟩ hA h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
