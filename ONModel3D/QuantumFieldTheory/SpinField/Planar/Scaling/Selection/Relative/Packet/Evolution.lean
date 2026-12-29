module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Cubic

/-! Use the same regular-letter posterior for the potential and
the law. All coefficient limits are taken on the true finite
Boltzmann experiments, before solving the center equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory Module MvPowerSeries Meet Meet.Reading Meet.Reading.Orbit
open Reference.Action (Series)
open Meet.Restart.Layer (Cubic advance unitTest average)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular weight_box)
open scoped Classical

variable {A Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (U : Cubic Γ K q) (e : Estimates hk) (hh : Homogeneous q)

structure Evolution (J : U.Sym hk →ₗ[ℝ] (ι → ℝ)) where
  T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk)
  posterior : ∀ x (hx : Series.term 0 x = 0), LocalTest.Predicts (weight_box e x hx) cubes.box (T x)
  basis : ι → U.Sym hk
  G : Module.End ℝ (U.Sym hk)
  split : Center.Splits (E := ↥(U.Sym hk)) (U.reduced hh e) basis (row (E := ↥(U.Sym hk)) J) G
  W : Series ι (U.Sym hk)
  F : ι → MvPowerSeries ι ℝ
  b : ι → MvPowerSeries ι ℝ
  Q : Series ι (Dual ℝ (regular hk))
  graph : Center.Graph (E := ↥(U.Sym hk)) basis (row (E := ↥(U.Sym hk)) J)
    (Center.Test.motion (E := ↥(U.Sym hk)) hh (U.I hk) (U.C e) T) W F
  center : ∀ i, constantCoeff (b i) = 0
  right : ∀ i, subst (step F) (b i) = X i
  left : ∀ i, subst b (step F i) = X i
  law : Center.Law F (T (Series.linear (U.I hk) W)) (average hk) (unitTest e) Q
  carries : ∀ u : Site → LocalTest.Density ι e,
    LocalTest.Agreement b (T (Series.linear (U.I hk) W)) u → Carries K (Center.Test.words e Q) F

variable {α : Type} [Fintype α] {V : α → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] {γ : α → ℝ}

theorem evolve (J : U.Sym hk →ₗ[ℝ] (ι → ℝ)) (L : ∀ i, U.Sym hk →ₗ[ℝ] V i)
    (hi : Mixing.Interior K) (hm : 2 ≤ width m)
    (hb : Controlled (joint U e J L)) (hs : Function.Surjective J)
    (hj : ∀ x, J (U.reduced hh e x) = J x)
    (hl : ∀ i x, L i (U.reduced hh e x) = γ i • L i x) (hn : ∀ i, γ i ≠ 1)
    (ht : SpatialTail (advance hh e) ∧ Insertion.Screen e)
    (hd : Decays (advance hh e) (high U e J L)) :
    Nonempty (Evolution U e hh J) := by
  obtain ⟨B,G,hG⟩ := cubic_split U e hh J L hb hs hj hl hn ht.1 hd
  obtain ⟨T,hT,hp⟩ := select ι e ht.2 hh
  obtain ⟨W,F,b,Q,hW,hb,hr,hl,hQ,_,_,hc⟩ :=
    Center.Test.expansion (E := ↥(U.Sym hk)) (G := G) (U := B)
      (J := row (E := ↥(U.Sym hk)) J) e hh (U.I hk) (U.C e) hT hi hm hG
  exact ⟨⟨T,hp,B,G,hG,W,F,b,Q,hW,hb,hr,hl,hQ,hc⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
