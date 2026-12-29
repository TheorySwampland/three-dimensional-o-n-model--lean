module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Addition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image

/-! On invariant letter tests we may project the field and
insertion terms together. Each later annular correction is a
projected report of the zero letter test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model

open Critical MeasureTheory Reference Meet.Reading
open Recovery.Smooth.Exterior (core information information_le)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Annulus (Local Prediction Bounded tiled scalar_sub component_mem add_tangent)
open Symmetry (scalar)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A) {r : Spacing} {H X Y : Field 2 → ℝ} {V : Field 2 → A → ℝ}

abbrev Direction (V : Field 2 → A → ℝ) : Prop :=
  Tangent (normalizedLaw Q) v.u v.U.letter V

theorem projected (x : v.U.Sym v.fixed)
    (hr : Report (normalizedLaw Q) v.W (v.U.I v.fixed x).val H V)
    (hm : Bounded H) (hi : ∀ b, Measurable[information (core v.u)] fun ω => V ω b)
    (hc : ∀ ω, ∑ b, V ω b = 0) (hb : ∃ C, ∀ ω, Variation V ω ≤ C) :
    ∃ Z, v.Direction Z ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation Z) p (normalizedLaw Q).toMeasure ≤
        lpNorm (Variation V) p (normalizedLaw Q).toMeasure) ∧
      Report (normalizedLaw Q) v.W (v.U.I v.fixed x).val (scalar H) Z := by
  have hl (b) : Measurable fun ω => V ω b := (hi b).mono (information_le _) le_rfl
  refine ⟨Symmetry.average v.U.letter V,Symmetry.tangent _ hi hc hb,
    fun p hp => Symmetry.average_norm _ v.system.normalized v.orthogonal hi hb hp,?_⟩
  exact Report.invariant v.U x hr v.sites (fun _ => rfl) v.system.normalized v.orthogonal
    v.equivariant ((hm.mem _ 2).integrable one_le_two)
    (fun b => (component_mem hl hb _ 2 b).integrable one_le_two)

structure Stage (n : ℕ) (X : Field 2 → ℝ) (F : Hilbert v.q) (V : Field 2 → A → ℝ) : Prop where
  tangent : v.Direction V
  report : Report (normalizedLaw Q) v.W F (scalar (tiled n X)) V

theorem correction (hx : Local r X) (hy : Prediction (normalizedLaw Q) v.radius X Y) (n : ℕ) :
    ∃ Z, v.Direction Z ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation Z) p (normalizedLaw Q).toMeasure ≤
        4*(width n:ℝ)^3 * lpNorm X p (normalizedLaw Q).toMeasure) ∧
      ∀ F V, v.Stage n X F V → v.Stage n Y F (V+Z) := by
  obtain ⟨T,hi,hc,hb,hl,hr⟩ := Annulus.replace v.q v.system.normalized v.actual.inside
    v.actual.room v.margin v.narrow (v.separated _) hx hy n
  have hm := (hy.local.tiled n).sub (hx.tiled n)
  have hz : (v.U.I v.fixed 0).val = 0 := by rw [map_zero]; rfl
  rw [← hz] at hr
  obtain ⟨Z,hZ,hN,hP⟩ := v.projected 0 hr hm hi hc hb
  rw [hz] at hP
  refine ⟨Z,hZ,fun p hp => (hN p hp).trans (hl p hp),fun F V h => ?_⟩
  have h₁ := (hx.tiled n).scalar
  have h₂ := hm.scalar
  refine ⟨add_tangent h.tangent hZ,?_⟩
  have he := h.report.add hP h₁.measurable h₂.measurable h.tangent.measurable hZ.measurable
    (h₁.pair h.tangent) (h₂.pair hZ)
  rwa [add_zero,scalar_sub,add_sub_cancel] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model
end
