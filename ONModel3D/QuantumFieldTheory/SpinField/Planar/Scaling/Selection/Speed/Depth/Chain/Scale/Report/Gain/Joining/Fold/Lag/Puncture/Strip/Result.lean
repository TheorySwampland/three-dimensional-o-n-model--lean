module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Claim

/-! On the common window, every strip admits both the variation estimate and the signed determinant estimate at arbitrary requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip

open Critical Reference Finset Filter Real
open MeasureTheory NonGaussian WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent power)
open Meet.Erase (inputs)
open Magnetic.Word.Random (Kernel Paid)
open Magnetic.Word.Survey (ring Ancestor)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Screen (Band)
open UniqueCFT.Report (Law)
open Magnetic.Word.Collar (Guard Guards Guarded small base)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m k s j B M : ℕ} {K : Channel (width m) A}
    {U : ℤ → Reference.Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}

variable [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C c : ℝ}
    (hi : Meet.Mixing.Interior K) {z : ℕ → ℤ → Letters A}

set_option maxHeartbeats 2100000 in
theorem result (hg : Guard ν ε C c) (hC : 0 < C) (hc : 0 < c)
    (hv : Guarded ν ε hi l T z) (hq : ∀ s i, Homogeneous (z s i))
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i)
    (hp : ∀ s i S y, 0 < entries (z s i) S y)
    (hr : Consistent U) (hb : Survey.Broad l T U)
    (ha : ∀ L ≤ l, ∀ a : ℕ → ℝ, Meet.PositiveScale L a →
      Meet.window a =O[L] (fun s => (T s:ℝ)) → Ancestor L a T z U) :
    Estimates l T K U := by
  constructor
  · intro M B
    obtain ⟨D,hD⟩ := eventually_atTop.mp (paid hi hg hC hc 0 M B)
    refine ⟨D,?_⟩
    filter_upwards [Collar.ready hi hv B] with s hs j hj t H u S hw a L I J _ _ F G hfg
    obtain ⟨N,hN,P,hP⟩ := Collar.placed m hw.depth hw.size hw.position
    let b := K.rule (fun _ => Classical.arbitrary A)
    let f : Kernel (↥S → A) I := ⟨F,hfg.left.1,hfg.left.2⟩
    let g : Kernel (↥S → A) J := ⟨G,hfg.right.1,hfg.right.2⟩
    have hu' := hs j (mem_Icc.mp hj).2 t hw.depth
    have hh := (hD j (mem_Icc.mp hj).1 hu' hw.height hw.size hN b L).2 (0 : Fin (0+1))
    have hS := hw.inside.trans (Critical.Cut.box_subset (Collar.inside B m j))
    rw [← Collar.base_pow]
    exact Latent.zero a f g (hu _ _ _) (measure hi a hS P hN b f g L (hq _ _) hP hfg 0 hh)
  intro k M B
  let P := fun (_ : ℕ) s j => Claim K U k M B s j
  have hh : Probe.Varies l T P := by
    intro L hl J₀ hj ht
    obtain ⟨R₀,_,h₁⟩ := Collar.costs hb hl hj ht k 4 B
    obtain ⟨S₀,_,h₂⟩ := Collar.costs hb hl hj ht k ((2*1+1)*2) B
    obtain ⟨C₀,_,h₃⟩ :=
      Collar.starts (ha L hl _ (Probe.positive hj) (Probe.short hj ht)) hj ht k B m
    obtain ⟨h,n,h₄⟩ := Collar.select B m k 1 M C₀ R₀ S₀
    refine ⟨0,?_⟩
    filter_upwards [ht,h₁,h₂,h₃ n,hj.eventually h₄,
      hj.eventually (paid hi hg hC hc k h B),(Collar.ready hi hv B).filter_mono hl]
      with s hjs hs ht' hu' h₅ h₆ h₇
    refine claim hi hr (hq s _) (hu s _) (hp s _) hs ht' h₅ hu' ?_
    exact fun _ _ _ hH ht hH' hN b => h₆ (h₇ _ hjs _ ht) hH hH' hN b
  exact Probe.uniform (P := P) (fun _ _ _ _ _ => le_rfl) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip
end
