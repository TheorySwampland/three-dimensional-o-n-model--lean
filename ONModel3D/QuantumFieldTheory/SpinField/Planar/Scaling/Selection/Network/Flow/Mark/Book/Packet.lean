module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State

/-! The exterior product at each stage of a packet is separated, including after earlier complementary insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Critical.Interaction (Kernel)
open Mobius.Table (Kit run)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry (Guard Inside scale Margin)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ} {Δ ε : ℝ} {k : Kit κ}
    {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)} {K : Kernel 2}
    {s : Diagram.Shape} {x : Diagram.Data s}
    {P : Cut.Program (Cut.Atom s) (Cut.Key s κ)}
    (m : Margin ε b.inner b.outer) (i : Diagram.Chain s)
    (hp : Guard F.ratio.val ε x P (Inside F.ratio.val ε x (x.2 i).1 (scale F.ratio.val x i 0 / 2)))

include m hp

theorem packet_guard (n : ℕ) (hn : n ≤ s.2.2 i) :
    Guard F.ratio.val ε x (Cut.Wall.packet ((b.scheme s).wall i) P n)
      (Inside F.ratio.val ε x (x.2 i).1 (scale F.ratio.val x i n / 2)) := by
  cases n with
  | zero => exact hp
  | succ n =>
    have hm : scale F.ratio.val x i n ≤ scale F.ratio.val x i (n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge (Nat.le_succ _)) (x.2 i).2.property.le
    exact (m.packet b.base F.ratio_ge b.small i n (Nat.le_of_succ_le hn) hp).mono
      fun _ hu => hu.mono (div_le_div_of_nonneg_right hm two_pos.le)

theorem pair_inside (L : Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ))
    (n : ℕ) (hn : n ≤ s.2.2 i) (j : κ) :
    b.rear ℝ (sphere F.ratio (x.2 i) n) j *
      Source.value L (token ℝ ∘ b.labels F.ratio x) (key D)
        (Cut.Wall.packet ((b.scheme s).wall i) P n) ∈ inside ℝ := by
  have hg := m.pair b.base F.ratio.property i n (Nat.lt_succ_of_le hn) j
    (packet_guard m i hp n hn)
  have h := Source.state L (key D)
    ((((b.scheme s).wall i n).outside j).mul (Cut.Wall.packet ((b.scheme s).wall i) P n)) (fun z =>
    Source.distinct b.unit F.ratio.property m.positive.le (hg.free z))
  rw [value_pair,b.rear_wall L D F.ratio x (fun _ => rfl)] at h
  exact h

theorem encode_packet (he : F.ends = b.ends) (hf : F.Prints Δ k)
    (hd : ∀ a c, k.entry a c = entry D a c) (h : Agrees L K Δ) (hs : Similar L)
    (n : ℕ) (hn : n ≤ s.2.2 i + 1) :
    encode Δ (Source.value L (token ℝ ∘ b.labels F.ratio x) (key D)
      (Cut.Wall.packet ((b.scheme s).wall i) P n)) =
    run K Δ k F.ratio.val (x.2 i).1 (x.2 i).2.val n
      (encode Δ (Source.value L (token ℝ ∘ b.labels F.ratio x) (key D) P)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' := Nat.le_of_succ_le_succ hn
    have ha : b.Fixed F.ratio x (token ℝ ∘ b.labels F.ratio x) := fun _ => rfl
    have hh := encode_erase he hf hd h hs _ _ (pair_inside m i hp L D n hn')
    rw [b.packet_wall L D F.ratio x ha] at hh
    rw [b.packet_wall L D F.ratio x ha,packet,run,hh]
    rw [b.packet_wall L D F.ratio x ha] at ih
    rw [ih (Nat.le_succ_of_le hn')]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
